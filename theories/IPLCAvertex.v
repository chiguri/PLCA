(** * 帰納的 PLCA は頂点条件を満たす

    PLCAvertex.v の抽象定理（耳の追加 ear_vertex、輪 cycle_local）を、
    帰納的構築の 4 つの構成子に当てはめる。 *)

From Stdlib Require Import List Relations Lia.
From PLCA Require Import EqIn Rotate SetRemove PLCAobject PLCAtrail PLCApath
  PLCAconstraints PLCAconsistency InductivePLCA IPLCAconsistency PLCAvertex.
Import ListNotations.

(** ** 補助 *)

Lemma LIn_iff (d : Line) (K : list Line) : LIn d K <-> In d K \/ In (reverse d) K.
Proof.
split; [apply LIn_cases |].
intros [H | H]; [now apply In_LIn | now apply In_LIn_rev].
Qed.

Lemma in_upto_rot_In (C : list Circuit) (c : Circuit) : In c C -> in_upto_rot C c.
Proof. intro H; exists c; split; [exact H | apply rotSame]. Qed.

Lemma in_upto_rot_Rot (C : list Circuit) (c c' : Circuit) : Rot c c' -> In c' C -> in_upto_rot C c.
Proof. intros R H; exists c'; split; assumption. Qed.

Lemma In_set_remove_neq (c c0 : Circuit) (C : list Circuit) :
  In c0 C -> c0 <> c -> In c0 (set_remove eq_listline_dec c C).
Proof.
induction C as [| c1 C IH]; intros H Hne; [contradiction |].
simpl; destruct (eq_listline_dec c c1) as [-> | N].
- destruct H as [E | H]; [congruence | exact H].
- destruct H as [<- | H]; [left; reflexivity | right; auto].
Qed.

Lemma trail_nil_eq {a b : Point} {pl : list Point} : trail a b pl [] -> a = b.
Proof. intro H; inversion H; reflexivity. Qed.

Lemma trail_first {a b : Point} {pl : list Point} {h : Line} {ll : list Line} :
  trail a b pl (h :: ll) -> fst h = a.
Proof. intro H; rewrite (trail_head H); reflexivity. Qed.

Lemma trail_last {a b : Point} {pl : list Point} {ll : list Line} {t : Line} :
  trail a b pl (ll ++ [t]) -> snd t = b.
Proof. intro H; rewrite (trail_tail H), last_last; reflexivity. Qed.

Lemma InPL_rev' (p : Point) (l : Line) : InPL p (reverse l) -> InPL p l.
Proof. destruct l; unfold InPL, reverse; simpl; tauto. Qed.

(** LP 一貫性を LIn の形で *)
Lemma LP_LIn {P : list Point} {L : list Line} {C : list Circuit} {A : list Area} {o : Circuit} :
  PLCAconsistency P L C A o -> forall p l, LIn l L -> InPL p l -> In p P.
Proof.
intros Hs p l Hl Hp; destruct Hs as [_ [LP _]].
apply LIn_cases in Hl; destruct Hl as [Hl | Hl]; [exact (LP p l Hl Hp) |].
apply (LP p (reverse l) Hl); destruct l; unfold InPL, reverse in *; simpl in *; tauto.
Qed.

(** w = lzx ++ lxy（z から y へ）の最初と最後 *)
Lemma w_first {x y z : Point} {pxy pzx : list Point} {lxy lzx : list Line} :
  trail x y pxy lxy -> trail z x pzx lzx -> lzx ++ lxy <> [] ->
  exists wh W, lzx ++ lxy = wh :: W /\ fst wh = z.
Proof.
intros Txy Tzx Hne.
destruct lzx as [| h lzx].
- rewrite (trail_nil_eq Tzx). destruct lxy as [| h lxy]; [contradiction |].
  exists h, lxy; split; [reflexivity | exact (trail_first Txy)].
- exists h, (lzx ++ lxy); split; [reflexivity | exact (trail_first Tzx)].
Qed.

Lemma w_last {x y z : Point} {pxy pzx : list Point} {lxy lzx : list Line} :
  trail x y pxy lxy -> trail z x pzx lzx -> lzx ++ lxy <> [] ->
  exists W wl, lzx ++ lxy = W ++ [wl] /\ snd wl = y.
Proof.
intros Txy Tzx Hne.
destruct lxy as [| h lxy] using rev_ind.
- rewrite <- (trail_nil_eq Txy). rewrite app_nil_r in *.
  destruct lzx as [| h lzx] using rev_ind; [contradiction |].
  exists lzx, h; split; [reflexivity | exact (trail_last Tzx)].
- exists (lzx ++ lxy), h; split; [now rewrite app_assoc | exact (trail_last Txy)].
Qed.

Lemma u_first {y z : Point} {pyz : list Point} {lyz : list Line} :
  trail y z pyz lyz -> lyz = [] \/ exists uh U, lyz = uh :: U /\ fst uh = y.
Proof.
intro T; destruct lyz as [| h lyz]; [now left | right; exists h, lyz; split; [reflexivity | exact (trail_first T)]].
Qed.

Lemma u_last {y z : Point} {pyz : list Point} {lyz : list Line} :
  trail y z pyz lyz -> lyz = [] \/ exists U ul, lyz = U ++ [ul] /\ snd ul = z.
Proof.
intro T; destruct lyz as [| h lyz] using rev_ind; [now left |].
right; exists lyz, h; split; [reflexivity | exact (trail_last T)].
Qed.

Lemma in_reorg (a b : Line) (K L : list Line) (d : Line) :
  In d (a :: b :: K ++ L) -> In d L \/ In d (a :: K ++ [b]).
Proof.
simpl; intros [E | [E | H]].
- right; now left.
- right; right; apply in_or_app; right; now left.
- apply in_app_or in H; destruct H as [H | H]; [right; right; apply in_or_app; now left | now left].
Qed.

Lemma Rot_app_eq (l1 l2 X Y : list Line) : l1 = X ++ Y -> l2 = Y ++ X -> Rot l1 l2.
Proof. intros -> ->; apply Rot_app. Qed.

(** ** 輪 *)

Lemma cycle_from_simplepath (C' : list Circuit) (x y : Point) (pl : list Point) (ll : list Line) :
  simplepath x y pl ll -> 2 <= length ll ->
  In ((y, x) :: ll) C' -> In (reverse_linelist ((y, x) :: ll)) C' ->
  forall p d d', In p pl -> fst d = p -> LIn d ((y, x) :: ll) -> fst d' = p -> LIn d' ((y, x) :: ll) ->
  clos_refl_trans Line (next_around C') d d'.
Proof.
intros Hsp Hlen Hc Hr p d d' Hp Hd HdL Hd' HdL'.
destruct (simplepath_lines_of _ _ _ _ Hsp) as [-> [Hnd [[M1 E1] [M2 E2]]]].
subst pl.
assert (EF : lines_of (x :: M1 ++ [x]) = lines_of (x :: M1) ++ [(y, x)]).
{ rewrite lines_of_snoc'. f_equal. f_equal.
  assert (E : last (x :: M1) x = last (M2 ++ [y]) x) by now rewrite E2.
  rewrite E, last_last; reflexivity. }
assert (HLF : forall e, LIn e ((y, x) :: lines_of (x :: M1)) -> LIn e (lines_of (x :: M1 ++ [x]))).
{ intros e He; rewrite EF; apply LIn_iff in He; apply LIn_iff.
  destruct He as [[E | H] | [E | H]].
  - left; apply in_or_app; right; left; exact E.
  - left; apply in_or_app; now left.
  - right; apply in_or_app; right; left; exact E.
  - right; apply in_or_app; now left. }
refine (cycle_local C' x M1 _ _ _ _ _ p d d' Hp Hd (HLF d HdL) Hd' (HLF d' HdL')).
- now inversion Hnd.
- now inversion Hnd.
- intro E; subst M1; simpl in Hlen; lia.
- apply (in_upto_rot_Rot _ _ ((y, x) :: lines_of (x :: M1))); [rewrite EF; apply (Rot_app (lines_of (x :: M1)) [(y, x)]) | exact Hc].
- apply (in_upto_rot_Rot _ _ (reverse_linelist ((y, x) :: lines_of (x :: M1)))); [| exact Hr].
  rewrite EF, reverse_linelist_snoc, reverse_linelist_cons.
  apply (Rot_app [reverse (y, x)] (reverse_linelist (lines_of (x :: M1)))).
Qed.

(** ** 本体 *)

Theorem IPLCA_vertex :
  forall P L C A o, I P L C A o -> PLCAvertex P L C.
Proof.
intros P L C A o HI.
induction HI as
  [ pl ll x y Hsp Hxy Hlen
  | P L C A o a x y z pxy pyz pzx lxy lyz lzx HI IH Ha Hca Txy Tyz Tzx HnL Hyz Hlyz Hlxz
  | P L C A o a x y z s e ap pxy pyz pzx al lxy lyz lzx HI IH Ha Hca Txy Tyz Tzx Hsp Hlen1 Hlen2 Hor Hfresh
  | P L C A o a x y ap al HI IH Ha Hsp Hxy Hlen Hfresh ].
- (* single_loop *)
  intros p d d' Hp [Hd HdL] [Hd' HdL'].
  refine (cycle_from_simplepath _ x y pl ll Hsp Hlen _ _ p d d' Hp Hd HdL Hd' HdL');
    simpl; tauto.
- (* add_inline *)
  assert (Hcon := @InductivePLCAconstraints P L C A o HI); assert (Hs := @InductivePLCAconsistency P L C A o HI).
  set (c := lxy ++ lyz ++ lzx) in *.
  assert (HcC : In c C) by (destruct Hs as [_ [_ [_ [_ [_ [AC _]]]]]]; exact (AC c a Ha Hca)).
  assert (HcL : forall l, In l c -> LIn l L) by (destruct Hs as [_ [_ [_ [CL _]]]]; intros l Hl; exact (CL l c HcC Hl)).
  assert (Hw : forall l, In l (lzx ++ lxy) -> LIn l L).
  { intros l Hl; apply HcL; unfold c; apply in_app_or in Hl; destruct Hl; apply in_or_app;
      [right; apply in_or_app; now right | now left]. }
  assert (Hu : forall l, In l lyz -> LIn l L).
  { intros l Hl; apply HcL; unfold c; apply in_or_app; right; apply in_or_app; now left. }
  destruct (add_pathpoint a x y z pxy pyz pzx lxy lyz lzx HI Hcon Hs Ha Hca Txy Tyz Tzx) as [Hx [Hy Hz]].
  assert (Hwne : lzx ++ lxy <> []).
  { intro E; apply (f_equal (@length _)) in E; rewrite length_app in E, Hlxz; simpl in E; lia. }
  assert (HLP := LP_LIn Hs).
  assert (Hfr : forall q, In q [] -> ~ In q P) by (intros q []).
  assert (Hnd : NoDup (@nil Point)) by constructor.
  assert (HP' : forall p, In p P -> In p P \/ In p []) by (intros; now left).
  assert (HL' : forall d, LIn d ((y, z) :: L) -> LIn d L \/ LIn d (lines_of (y :: [] ++ [z]))).
  { intros d Hd; unfold LIn in *; simpl in *; tauto. }
  assert (Hc : Rot c (lyz ++ lzx ++ lxy)).
  { unfold c; rewrite (app_assoc lyz lzx lxy); apply (Rot_app lxy (lyz ++ lzx)). }
  assert (Hc1 : in_upto_rot
     (((z, y) :: lyz) :: (lxy ++ (y, z) :: lzx) :: set_remove eq_listline_dec c C)
     (lyz ++ reverse_linelist (lines_of (y :: [] ++ [z])))).
  { apply (in_upto_rot_Rot _ _ ((z, y) :: lyz)); [apply (Rot_app lyz [(z, y)]) | left; reflexivity]. }
  assert (Hc2 : in_upto_rot
     (((z, y) :: lyz) :: (lxy ++ (y, z) :: lzx) :: set_remove eq_listline_dec c C)
     (lines_of (y :: [] ++ [z]) ++ lzx ++ lxy)).
  { apply (in_upto_rot_Rot _ _ (lxy ++ (y, z) :: lzx)); [| right; left; reflexivity].
    rewrite app_assoc; apply (Rot_app ((y, z) :: lzx) lxy). }
  assert (Hoth : forall c0, In c0 C -> c0 <> c ->
     In c0 (((z, y) :: lyz) :: (lxy ++ (y, z) :: lzx) :: set_remove eq_listline_dec c C)).
  { intros c0 H0 N0; right; right; now apply In_set_remove_neq. }
  assert (Hwf : exists wh W, lzx ++ lxy = wh :: W /\ fst wh = z /\ LIn wh L).
  { destruct (w_first Txy Tzx Hwne) as [wh [W [E F]]]; exists wh, W; repeat split; auto.
    apply Hw; rewrite E; now left. }
  assert (Hwl : exists W wl, lzx ++ lxy = W ++ [wl] /\ snd wl = y /\ LIn wl L).
  { destruct (w_last Txy Tzx Hwne) as [W [wl [E F]]]; exists W, wl; repeat split; auto.
    apply Hw; rewrite E; apply in_or_app; right; now left. }
  assert (Huf : lyz = [] \/ exists uh U, lyz = uh :: U /\ fst uh = y /\ LIn uh L).
  { destruct (u_first Tyz) as [E | [uh [U [E F]]]]; [now left | right; exists uh, U; repeat split; auto].
    apply Hu; rewrite E; now left. }
  assert (Hul : lyz = [] \/ exists U ul, lyz = U ++ [ul] /\ snd ul = z /\ LIn ul L).
  { destruct (u_last Tyz) as [E | [U [ul [E F]]]]; [now left | right; exists U, ul; repeat split; auto].
    apply Hu; rewrite E; apply in_or_app; right; now left. }
  assert (Hun : lyz = [] -> y = z /\ (@nil Point) <> []).
  { intro E; rewrite E in Hlyz; simpl in Hlyz; lia. }
  exact (ear_vertex P P L ((y, z) :: L) C _ c lyz (lzx ++ lxy) y z []
           IH HLP Hy Hz Hfr Hnd HP' HL' Hc Hc1 Hc2 Hoth Hwf Hwl Huf Hul Hun).
- (* add_inpath *)
  assert (Hcon := @InductivePLCAconstraints P L C A o HI); assert (Hs := @InductivePLCAconsistency P L C A o HI).
  set (c := lxy ++ lyz ++ lzx) in *.
  assert (HcC : In c C) by (destruct Hs as [_ [_ [_ [_ [_ [AC _]]]]]]; exact (AC c a Ha Hca)).
  assert (HcL : forall l, In l c -> LIn l L) by (destruct Hs as [_ [_ [_ [CL _]]]]; intros l Hl; exact (CL l c HcC Hl)).
  assert (Hw : forall l, In l (lzx ++ lxy) -> LIn l L).
  { intros l Hl; apply HcL; unfold c; apply in_app_or in Hl; destruct Hl; apply in_or_app;
      [right; apply in_or_app; now right | now left]. }
  assert (Hu : forall l, In l lyz -> LIn l L).
  { intros l Hl; apply HcL; unfold c; apply in_or_app; right; apply in_or_app; now left. }
  destruct (add_pathpoint a x y z pxy pyz pzx lxy lyz lzx HI Hcon Hs Ha Hca Txy Tyz Tzx) as [Hx [Hy Hz]].
  assert (Hwne : lzx ++ lxy <> []).
  { intro E; apply (f_equal (@length _)) in E; rewrite length_app in E, Hlen2; simpl in E; lia. }
  destruct (simplepath_lines_of _ _ _ _ Hsp) as [Eal [Hnd [[M1 E1] [M2 E2]]]].
  (* F = lines_of (y :: ap ++ [z]) は (y,s) :: al ++ [(e,z)] *)
  assert (EF : lines_of (y :: ap ++ [z]) = (y, s) :: al ++ [(e, z)]).
  { rewrite lines_of_snoc'.
    assert (Ey : lines_of (y :: ap) = (y, s) :: al) by (rewrite E1, lines_of_cons2, <- E1, Eal; reflexivity).
    assert (Ee : last (y :: ap) y = e).
    { rewrite E2; change (y :: M2 ++ [e]) with ((y :: M2) ++ [e]); apply last_last. }
    rewrite Ey, Ee; reflexivity. }
  assert (HLP := LP_LIn Hs).
  assert (HP' : forall p, In p (ap ++ P) -> In p P \/ In p ap).
  { intros p Hp; apply in_app_or in Hp; tauto. }
  assert (HL' : forall d, LIn d ((y, s) :: (e, z) :: al ++ L) -> LIn d L \/ LIn d (lines_of (y :: ap ++ [z]))).
  { intros d Hd; rewrite EF; apply LIn_iff in Hd; rewrite !LIn_iff.
    destruct Hd as [H | H]; apply in_reorg in H; tauto. }
  assert (Hc : Rot c (lyz ++ lzx ++ lxy)).
  { unfold c; rewrite (app_assoc lyz lzx lxy); apply (Rot_app lxy (lyz ++ lzx)). }
  set (C' := ((((s, y) :: lyz) ++ (z, e) :: reverse_linelist al)
              :: (lxy ++ ((y, s) :: al) ++ (e, z) :: lzx)
              :: set_remove eq_listline_dec c C)).
  assert (Hc1 : in_upto_rot C' (lyz ++ reverse_linelist (lines_of (y :: ap ++ [z])))).
  { apply (in_upto_rot_Rot _ _ (((s, y) :: lyz) ++ (z, e) :: reverse_linelist al)); [| left; reflexivity].
    assert (ER : reverse_linelist ((y, s) :: al ++ [(e, z)]) = (z, e) :: reverse_linelist al ++ [(s, y)]).
    { rewrite reverse_linelist_cons, reverse_linelist_app; reflexivity. }
    rewrite EF, ER.
    replace (lyz ++ (z, e) :: reverse_linelist al ++ [(s, y)]) with ((lyz ++ (z, e) :: reverse_linelist al) ++ [(s, y)])
      by (rewrite <- app_assoc; reflexivity).
    exact (Rot_app (lyz ++ (z, e) :: reverse_linelist al) [(s, y)]). }
  assert (Hc2 : in_upto_rot C' (lines_of (y :: ap ++ [z]) ++ lzx ++ lxy)).
  { apply (in_upto_rot_Rot _ _ (lxy ++ ((y, s) :: al) ++ (e, z) :: lzx)); [| right; left; reflexivity].
    rewrite EF.
    apply (Rot_app_eq _ _ ((y, s) :: al ++ (e, z) :: lzx) lxy);
      simpl; rewrite <- ?app_assoc; reflexivity. }
  assert (Hoth : forall c0, In c0 C -> c0 <> c -> In c0 C').
  { intros c0 H0 N0; right; right; now apply In_set_remove_neq. }
  assert (Hwf : exists wh W, lzx ++ lxy = wh :: W /\ fst wh = z /\ LIn wh L).
  { destruct (w_first Txy Tzx Hwne) as [wh [W [E F]]]; exists wh, W; repeat split; auto.
    apply Hw; rewrite E; now left. }
  assert (Hwl : exists W wl, lzx ++ lxy = W ++ [wl] /\ snd wl = y /\ LIn wl L).
  { destruct (w_last Txy Tzx Hwne) as [W [wl [E F]]]; exists W, wl; repeat split; auto.
    apply Hw; rewrite E; apply in_or_app; right; now left. }
  assert (Huf : lyz = [] \/ exists uh U, lyz = uh :: U /\ fst uh = y /\ LIn uh L).
  { destruct (u_first Tyz) as [E | [uh [U [E F]]]]; [now left | right; exists uh, U; repeat split; auto].
    apply Hu; rewrite E; now left. }
  assert (Hul : lyz = [] \/ exists U ul, lyz = U ++ [ul] /\ snd ul = z /\ LIn ul L).
  { destruct (u_last Tyz) as [E | [U [ul [E F]]]]; [now left | right; exists U, ul; repeat split; auto].
    apply Hu; rewrite E; apply in_or_app; right; now left. }
  assert (Hun : lyz = [] -> y = z /\ ap <> []).
  { intro E; rewrite E in Tyz; split; [exact (trail_nil_eq Tyz) | rewrite E1; discriminate]. }
  exact (ear_vertex P (ap ++ P) L _ C C' c lyz (lzx ++ lxy) y z ap
           IH HLP Hy Hz Hfresh Hnd HP' HL' Hc Hc1 Hc2 Hoth Hwf Hwl Huf Hul Hun).
- (* add_loop *)
  assert (Hcon := @InductivePLCAconstraints P L C A o HI); assert (Hs := @InductivePLCAconsistency P L C A o HI).
  assert (HLP := LP_LIn Hs).
  destruct (simplepath_lines_of _ _ _ _ Hsp) as [Eal [Hnd [[M1 E1] [M2 E2]]]].
  assert (Hxa : In x ap) by (rewrite E1; left; reflexivity).
  assert (Hya : In y ap) by (rewrite E2; apply in_or_app; right; left; reflexivity).
  (* 輪の Line の端点はすべて ap の点 *)
  assert (Hcyc : forall l, LIn l ((y, x) :: al) -> In (fst l) ap /\ In (snd l) ap).
  { intros [l1 l2] Hl; apply LIn_iff in Hl; unfold reverse in Hl; cbn [fst snd] in *.
    destruct Hl as [[E | H] | [E | H]].
    - injection E as <- <-; tauto.
    - rewrite Eal in H; apply lines_of_in in H; tauto.
    - injection E as <- <-; tauto.
    - rewrite Eal in H; apply lines_of_in in H; tauto. }
  assert (Split : forall l, LIn l ((y, x) :: al ++ L) -> LIn l ((y, x) :: al) \/ LIn l L).
  { intros l Hl; apply LIn_iff in Hl; rewrite !LIn_iff.
    destruct Hl as [[E | H] | [E | H]];
      try (apply in_app_or in H; destruct H as [H | H]); simpl; tauto. }
  intros p d d' Hp [Hd HdL] [Hd' HdL'].
  apply in_app_or in Hp; destruct Hp as [Hpa | HpP].
  + (* 新しい Point：輪の上 *)
    assert (Only : forall e, fst e = p -> LIn e ((y, x) :: al ++ L) -> LIn e ((y, x) :: al)).
    { intros e He HeL; destruct (Split e HeL) as [H | H]; [exact H |].
      exfalso; apply (Hfresh p Hpa), (HLP p e H); unfold InPL; now left. }
    refine (cycle_from_simplepath _ x y ap al Hsp Hlen _ _ p d d' Hpa Hd (Only d Hd HdL) Hd' (Only d' Hd' HdL'));
      simpl; tauto.
  + (* 古い Point：新しい Line は付かない *)
    assert (Only : forall e, fst e = p -> LIn e ((y, x) :: al ++ L) -> LIn e L).
    { intros e He HeL; destruct (Split e HeL) as [H | H]; [| exact H].
      exfalso; apply (Hfresh p); [rewrite <- He; exact (proj1 (Hcyc e H)) | exact HpP]. }
    apply (crt_mono (next_around C)).
    * intros e1 e2 [c0 [Hc0 Hn0]]; apply rt_step; exists c0; split; [simpl; tauto | exact Hn0].
    * apply (IH p d d' HpP); split; auto.
Qed.

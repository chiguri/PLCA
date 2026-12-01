# PLCA3 — PLCA 平面性の Rocq 9 での再検証

PLCA2（Coq 8.4pl6 向け、最終コミット 859b682 / 2016-08-03）を Rocq 9.0 に移植し、
平面性の証明（Moriguchi, Goto, Takahashi, SCSS 2016 の Theorem 5.1）が本当に通るかを確認するためのプロジェクト。

## 現状

### 「平面である」の定義（目標1、2026-11-30）

`Parameter PLCAplanar` と `Axiom PLCA_is_planar` は削除し、`theories/PLCAembedding.v` で具体的に定義した。

`PLCAplanar P L C A o := exists emb : Point -> Q×Q, PLCAembedding P L A o emb`

各 Line は両端点の像を結ぶ**直線の線分**として描く。条件（`Record PLCAembedding`）：

| フィールド | 意味 |
|---|---|
| `emb_injective` | 異なる Point は異なる場所へ |
| `emb_point_line` | Point が Line に乗るのはその端点のときだけ |
| `emb_line_line` | 異なる Line の共有点は、共通の端点 Point に限る（交差・重なりなし） |
| `emb_area_wind` | Area の巻き数（周の Circuit の巻き数の和）は図形外で 0 か 1 |
| `emb_area_point` / `emb_area_line` | Area の領域（巻き数 1）に境界以外の Point / Line が浮いていない |
| `emb_area_connected` | Area の領域はひとつながり（図形に触れない折れ線で結べる） |
| `emb_outer_point` / `emb_outer_line` | outermost の外側に Point / Line がない（内側の巻き数 -1） |

- 向きの約束：Area は周の各 Circuit の左側にある（外周は反時計回り、穴は時計回り、outermost は時計回り）。論文図6の向きと一致する。鏡像で反転するだけなので一般性は失われない。
- 「指定にない Circle が面していない」は、`emb_area_wind`・`emb_area_line` と consistency から導ける（その Circle の辺は Area の周の辺でなければならない）ので、独立の条件にはしていない。
- `emb_area_wind`（0 か 1）と `emb_area_connected` は指定の条件に追加したもの。無いと、離れた 2 つの三角形の内側を 1 つの Area として登録した図形も「平面」になり、euler が成り立たない。
- `PLCAgeometry.v`：線分上判定 `on_seg`、巻き数 `wind_edge`（+x 方向の半直線と辺の符号つき交差数、半開区間の規則）。座標が Q なので、線分同士の交点や中点は必ず Q×Q に入り、Q 上の判定と実平面上の判定が一致する。
- `tests/Examples.v`：論文図6の三角形と、穴あき正方形で巻き数を計算して確認（向きを逆にした Area が -1 になる反例も含む）。
- `tests/Triangle.v`：論文図6の三角形が `PLCAembedding` の 9 条件をすべて満たすことを証明（`triangle_planar`、公理なし）。定義が矛盾していないことの確認。
- `PLCAgeometry.v` の補題：`on_seg_param` / `param_on_seg`（線分上の点 ⇔ a + t(b−a), t∈[0,1]）、`convex_pos` など。

`PLCAequiv.v`：PLCA-equivalence の定義（PLCA2 の PLCAequivalence.v から定義部分だけ取り出したもの）と、埋め込み・euler がそれで保たれることの証明。
`ReplaceCircuit.v`・`PLCAconnectpath.v` は機械変換のまま通ったので `theories/` へ移した（`wip/` からは削除）。

目標2は `PLCA_is_planar_statement`（PLCAplanar.v）として命題の形で置き、公理にはしていない。
`IPLCA_is_planar` はこの命題を仮定として受け取る形に変えた。

`Print Assumptions` は `IPLCA_satisfies_planarity_condition`・`IPLCA_is_planar` ともに Closed under the global context。

### 平面性条件（論文 Theorem 5.1）

- **B（組合せ的 Realizability）完了（2026-12-01 12:17）**：`Realize.v` の `PLCA_realizable`（条件 ∧ euler を満たす式は I で作れる式と ≈'）。公理なし。

- `theories/` の PLCA2 由来ファイルは Rocq 9.0.0 + Stdlib 9.0.0 でコンパイル成功。
- `IPLCA_satisfies_planarity_condition`（帰納的 PLCA は constraints / consistency / vertex / connected / euler を満たす）は公理・admit なし。頂点条件の部分は 2026-12-01 に追加。

## 頂点条件の追加（2026-12-01）

### きっかけになった反例

`tests/TwoSquares.v`。2 つの正方形 Q1 = u-a-v-b と Q2 = u-c-v-d が、向かい合う 2 点 u, v だけを共有する。
Circuit は各正方形を一周するもの（両向き）だけにし、o = Q1r、A = [[Q1]; [Q2]; [Q2r]] とする。

- `two_squares_old_conditions`：constraints・consistency・connected・euler（6 − 8 − 4 + 2·3 = 0）をすべて満たす。
- `two_squares_not_planar`：埋め込みは存在しない。Q2 の点 c は outermost の内側にあるので、Area [Q1] の巻き数が 1 になり、「Area の中に他の Point がない」に反する。
- `old_conditions_not_sufficient`：したがって、頂点条件なしの条件では「euler ⇒ 平面」は成り立たない。
- `two_squares_not_vertex`：この例は頂点条件を満たさない。
- いずれも公理なし。

原因は、各 Point のまわりで Circuit がどうつながるかを、どの条件も縛っていなかったこと。u には 4 本の Line が出ているが、Circuit をたどると (u,a)→(u,b) と (u,c)→(u,d) の 2 組に分かれ、平面の点のまわりのように 1 周にならない。いわば 2 つの球面を 2 点でくっつけた形で、euler の数え方ではこのずれが打ち消されてしまう。

### 頂点条件（`PLCAvertex.v`）

各 Point p について：
1. p から出る Line (p,q0) をどれか 1 つ取る。
2. (q0,p) を含む Circuit で、その直後に続く Line (p,q1) に移る（向きつきの Line はちょうど 1 つの Circuit に 1 回だけ現れるので、これは 1 本に決まる）。
3. これを繰り返すと、p から出る Line がすべて現れる。

Area が周の Circuit の左側にあるという埋め込みの約束のもとでは、p のまわりを時計回りにたどることにあたる。
`PLCAplanarity_condition` と `PLCA_is_planar_statement`（目標2）に、この条件を加えた。

### 帰納的 PLCA は頂点条件を満たす（`IPLCAvertex.v`）

`IPLCA_vertex`：論文 Theorem 5.1 の拡張分。公理なし。`IPLCA_satisfies_planarity_condition` は頂点条件込みで成り立つ。

- `PLCAvertex.v` の抽象定理
  - `ear_step` / `ear_reach`：Circuit u ++ w を、新しい道 F で u ++ rev F と F ++ w に分けても、古い next_around の 1 歩は新しい数歩で置き換えられる。
  - `ear_vertex`：耳 F を足しても頂点条件は保たれる（`add_inline` は F が 1 本、`add_inpath` は途中に新しい点がある場合）。
  - `cycle_local`：単純閉路の各点で、出る Line は前後の 2 本だけで、互いに 1 歩で移れる（`single_loop`・`add_loop`）。
- `IPLCAvertex.v`：4 つの構成子をこれらに当てはめる。

## 目標2・3 の進め方（案）

記号：Cond = constraints ∧ consistency ∧ vertex ∧ connected、Emb = 埋め込みが存在（PLCAplanar）、I = 帰納的構築、≈ = PLCA-equivalence。

| | 内容 | 状態 |
|---|---|---|
| (A) | I ⇒ Cond ∧ euler | 済（PLCA2 から移植） |
| (B) | Cond ∧ euler ⇒ ∃ I' ≈（組合せ的 Realizability、論文 Thm 5.2） | PLCA2 に途中まで（`wip/`、admit あり、Lemma 5.1 は手証明のみ） |
| (C) | I ⇒ Emb | 未着手 |
| (D) | Cond ∧ Emb ⇒ ∃ I' ≈（幾何的分解） | 未着手 |
| (E) | Emb と euler は ≈ で保たれる | **済**（`PLCAequiv.v`：`PLCAeq_planar`, `PLCAeq_euler`, `PLCAeq_vertex`、論文 Lemma 4.1） |

- 目標2 の ⇒（euler ⇒ Emb）= (B) + (C) + (E)
- 目標2 の ⇐（Emb ⇒ euler）= (D) + (A) + (E)
- 目標3（平面な PLCA はすべて I で作れる）= (D)。組合せ版としては (B)

難所：

- (C) の `add_inline`：既存の 2 点 y, z を新しい 1 本の線分で結ぶが、面が凸でないと線分が面の中を通らない。線分で描く以上、描き直し（Fáry の定理相当）が必要になる。`add_inpath` / `add_loop` は新しい点を自由に置けるので、面の中に収まるよう配置できる見込み。候補：(1) 帰納法の不変条件を強める（例：各面が凸になるよう描き直せることを保つ）、(2) まず折れ線の埋め込みを作り、別に「折れ線 ⇒ 線分」(Fáry) を示す。
- (D)：多角形版の Jordan 曲線定理（巻き数で内外が決まり、内外はそれぞれ連結）と、「2 つの異なる Area にはさまれた Line を取り除くと、その 2 つの領域がつながって 1 つの Area になる」補題が中心。帰納法で `single_loop` まで分解する。
- 着手順の提案：~~図6の三角形で `PLCAembedding` を完全に証明~~（済）→ ~~(E)~~（済）→ 多角形の基本補題 → (D) → (C) → (B)。

## B（組合せ的 Realizability）の分析（2026-12-01）

頂点条件込みの条件で B は数学的には成り立つ見込み。手証明の筋：

1. **球面と木**：頂点条件のもとでは「点と Line でつながった成分」＝「Circuit を面とする組合せ地図の連結成分」。
   各成分の χ = V − E + F は 2 以下（連結な地図の一般論）。これと connected から、
   euler ⇔「各成分の χ = 2（球面）」かつ「成分と Area（と外側）を Circuit で結んだグラフ H が木」。
2. **外せる部分の存在（論文 Lemma 5.1 の置き換え）**：H を外側を根とする木とみて、最も深い成分 K を取る。K の内側の面の Area はどれも穴のない 1 Circuit の Area。
   - K が単純閉路なら、K ごと外す（add_loop の逆）。
   - そうでなければ、K の外周（閉じた trail）から始めた耳分解の「最後の耳」E を外す。E の両側は K の内側の面（どちらも outermost でない）で、K − E は橋をもたないので、両側の Circuit は E だけを共有し、つなぐと trail になる（add_inline / add_inpath の逆）。
3. 外した式が条件をすべて満たすこと、足し戻すと元と同値になること（簿記的だが量が多い）。
4. 同値の特徴づけ（論文 Lemma 4.2）。PLCA2 の `PLCAequivalence.v`・`PLCAequivalenceIso.v` にあるが、Rocq 9 では自動生成の変数名の違いで多数壊れている。

**進捗：** 1 の土台として `Graph.v`（連結なグラフでは 辺 ≥ 点 − 1）と `MapEuler.v`（`map_euler`：頂点条件をもつ連結な地図で |P| + |C| ≤ |L| + 2、両側が別の Circuit である Line を外す帰納法）を証明済み（公理なし）。

**段階 2 済（2026-12-01 01:57、`Components.v`、公理なし）：**
- `Graph.v` を等号が決定可能な任意の型 V に一般化し、到達可能性の決定手続き `gconn_dec` を追加。BFS ではなく「辺 (a,b) を足したグラフで p から q へ行ける ⇔ 元のグラフで行けるか、a か b を経由して行ける」（`gconn_cons_iff`）を使った辺の数の帰納法なので、燃料は不要。
- 成分は代表元 `rep p`（P の中で p と Line でつながる最初の Point）で表す。成分 r の Point・Line・Circuit は `Pr r`・`Lr r`・`Cr r`（Circuit は先頭の点 `cpt c` の代表元で分類）。成分の代表元の列は `R = nodup (map rep P)`。
- `component_ok`：各成分が `MapOK` を満たす（頂点条件と連結性も成分に制限できる）。
- `sum_components`：|P| + |C| ≤ |L| + 2k（k = |R|）。
- `H_count`：成分（`inl r`）と Area（`inr a`）を頂点、outermost 以外の Circuit c を辺 (成分(c), c の Area) とするグラフ H は、connected から連結。したがって k + |A| ≤ |C|。
- `PLCA_euler_le`：（euler を仮定せずに）つねに |P| + 2|A| ≤ |L| + |C|。
- `euler_tight`：euler が成り立てば k + |A| = |C|（H は木）、かつ各成分で |P_r| + |C_r| = |L_r| + 2（球面）。

段階 3 で使う予定の数え上げ（最も深い成分の存在を、木のたどりなしで示す）：
Circuit が 2 つ以上の Area を「多い Area」、成分 K について「o であるか多い Area に属する K の Circuit の数」を m_K とする。
H の辺のうち多い Area へ行くものの数を E' とすると、1 つだけの Area は葉なので E' = (|C| − 1) − (1 つだけの Area の数) = k + (多い Area の数) − 1、
また E' ≥ 2·(多い Area の数)、Σ m_K = E' + 1。すべての K で m_K ≥ 2 と仮定すると矛盾するので、m_K ≤ 1 の成分 K がある。
この K では、高々 1 つを除くすべての Circuit c の Area が [c] だけ（穴なし）。

**段階 3 前半 済（2026-12-01、`Deepest.v`、公理なし）：**
- `sole c`：[c] だけからなる Area がある（穴のない面）。outermost は単独でない。`N r`：成分 r の単独でない Circuit の数。
- `world` / `world_all`：成分 r の（outermost 以外の）Circuit がすべて単独なら、PLCAconnect は成分 r の外へ出られないので、すべての Point が成分 r にある（k = 1）。
- `N_pos`：どの成分でも N r ≥ 1（outermost が成分に入ってしまうので）。
- `areas_perm`：Area の Circuit を並べたものは、outermost 以外の Circuit の並べ替え。
- `deepest`：euler のもとで N r = 1 の成分がある（上の数え上げ）。この成分を K、その単独でない Circuit を c0 とする。
  k ≥ 2 なら `world_all` から o は K に入らず、c0 は 2 つ以上の Circuit をもつ Area に属する。k = 1 なら c0 = o。

### 段階 3 後半の設計（2026-12-01）：耳の存在を耳分解で示す

K（連結、χ = 2、各 Circuit は閉じた trail なので、どの Line も両側の Circuit が異なる）について、K が単純閉路でなければ、
次の性質をもつ耳 F（y から z への道、y = z も可）がある：
(a) F の途中の点は K で次数 2、(b) F の両側の Circuit n1 ≠ n2 はちょうど F だけを共有する（つなぐと閉じた trail になる）、
(c) n1 は単独、n2 は outermost でない（n2 は c0 でもよい）。これで add_inline（F が 1 本）か add_inpath の逆になる。

手順：
1. **グラフの耳分解**（平面性と無関係）：G が連結で橋がなく、H ⊆ G が連結で橋がない部分（閉じた trail の Line 全体など）で H ≠ G なら、
   G − F が連結で橋がなく H を含む耳 F（途中の点は G で次数 2、F の Line は H にない）がある。
   H から耳を 1 つずつ足して G に達する列をつくり、最後の耳をとる（耳の存在：H に触れる H の外の Line e を取り、G − e で e の先から H へ戻る最短の道）。
2. **球面では「両側が同じ Circuit の Line は橋」**：両側が同じ Circuit f = l X (rev l) Y の Line l を外して G − l が連結なら、
   f を X と Y に分けた地図が MapOK を満たし、|C| が 1 増え |L| が 1 減るので `map_euler` に反する（X が空なら端点の次数が 1 で連結性に反する）。
   地図の手術として「両側が同じ Line を外して Circuit を 2 つに分ける」を作る（MapEuler の Delete と同程度）。
3. **耳を外した地図**：F の最初の Line を MapEuler の Delete で外し（両側が異なる）、残りは端点の次数が 1 の Line を順に外す（「垂れ下がった Line を外す」手術）。
   n1 と n2 が F 以外の Line l' を共有していたら、外した後の地図で l' の両側が同じ Circuit になるが、1 により G − F には橋がないので 2 に反する。よって (b)。
4. **(c) の選び方**：H を次のように選ぶ。k = 1（c0 = o、o は単純閉路）なら H = o の Line。K の Line が o の Line だけなら K は単純閉路（single_loop）。
   k ≥ 2 なら、K の Line が c0 の Line だけでなければ H = c0 の Line、そうなら H = c0 以外の Circuit f の Line（K の Line が f の Line だけなら |C_K| = 2 で単純閉路）。
   F の Line は H にないので、F の両側は H をとった Circuit ではない。両側のうち c0 でない方を n1（単独）とする。k = 1 では両側とも o でない。
5. K が単純閉路（|C_K| = 2）なら、k = 1 なら single_loop、k ≥ 2 なら add_loop の逆。

**手順 2 済（2026-12-01、`Split.v`、公理なし）：** `same_face_bridge`：|P| + |C| = |L| + 2 の地図（`MapOK`）で、
Circuit c が l と reverse l の両方を含むなら、l を外したグラフは連結でない。
c を l X1 (reverse l) X2 と回したとき、連結なら X1・X2 は空でなく（空なら端点から出る Line が r だけになる、`X1_nonempty`）、
c を X1 と X2 に分けた地図が `MapOK` を満たす（`split_ok`）ので、`map_euler` に反する。

**手順 1 済（2026-12-01、`Ear.v`、公理なし）：** `last_ear`：G が連結で橋がなく（`conn_on`・`bridgeless_on`、橋がないは「各 Line の両端が、その Line を除いてもつながる」）、
H ⊆ G も連結で橋がなく空でなく、H にない G の Line があるとき、H ⊆ H' ⊆ G で連結・橋なしの H' と、H' に対する耳 F（`ear`）があって、G = H' ∪ F。
- 耳 F は y から z への walk で、出発点が互いに異なり（`map fst F` が NoDup）、z は途中に現れず、y = z なら 3 本以上。y・z は H' に触れ、途中の点は H' に触れない。F の Line は G にあり H' にない。
- `ear_exists`：H の外で H に触れる Line e = (u, w) を取る（なければ連結性から境目の Line を取る、`crossing`）。w も H に触れれば [e] が耳。そうでなければ G − e で w から u へ戻る単純な道（`simple_walk`）の、最初に H に触れるところまでを e につなぐ（`first_hit`）。
- `ear_ul_distinct`：耳の Line は向きを無視しても互いに異なる。`ext_conn`・`ext_bl`：H に耳を足しても連結で橋がない。
- `last_ear`：H の外の G の Line の数についての帰納法。

**手順 3 の地図の部分 済（2026-12-01 03:53、`EarDelete.v`、公理なし）：** `ear_delete_ok`（新しい地図が `MapOK`）、`ear_delete_sphere`（|P| + |C| = |L| + 2 が保たれる。耳の Line が向きを無視しても互いに異なることを仮定に使う）。
**手順 3 済（2026-12-01 03:58、`EarFace.v`、公理なし）：** `map_ear`：球面の地図で、どの Circuit も l と reverse l を両方含まない（`two_sided`）とき、
`last_ear` の結果（H'、耳 F、G = H' ∪ F、H' は連結で橋なし）から、F ++ U・(reverse_linelist F) ++ W の形の Circuit n1 ≠ n2 で、
U ++ W ≠ []、n1 と n2 は F 以外を共有しない（U の d について reverse d は W にない）、耳を外した地図も MapOK で球面、となるものがある。
F が両側で連続することは、途中の点から出る Line が 2 本だけであることと `two_sided` から（`face_next`・`face_next_rev`・`chain_rot`）。
F 以外を共有しないことは、共有すると外した地図で両側が同じになり `same_face_bridge` に反し、H' に橋がないことと矛盾する、で示した。
`ear_of_map`：球面で `two_sided` な地図と面 h について、h の Line だけでない Line があれば、h に触れない耳とその両側の Circuit について上の性質がすべて成り立つ（Line 全体と h が連結で橋なしであることを示して `last_ear` と `map_ear` をつないだもの）。
**地図レベルの場合分け 済（2026-12-01 04:03、`Removable.v`、公理なし）：** `map_cases`：球面で two_sided な地図と面 c0 について、
(耳) 両側 n1, n2 の少なくとも一方が c0 でない耳がある（`ear_data`：耳の性質・両側の形・F 以外を共有しない・外した地図も球面）、または
(単純閉路) 面はちょうど 2 つ c0 と g で、c0 は g を逆にたどったもの、g の出発点は互いに異なり全 Line を通る、|P| = |L|。
c0 が全 Line を通らなければ h = c0 で耳を取る。通るなら c0 の Line の逆を含む面 g をとり、g が全 Line を通らなければ h = g で耳を取る（両側とも g でないので、どちらかは c0 でない）。通るなら単純閉路。
**段階 3 済（2026-12-01 04:04、`Stage3.v`、公理なし）：** `stage3`：条件と euler を満たす PLCA に、成分 r と、その単独でない唯一の Circuit c0 があり
（他の Circuit はすべて単独、outermost がこの成分にあれば c0 = outermost）、成分の地図について `map_cases` の結論が c0 に対して成り立つ。
各 Circuit が trail なので l と reverse l を両方含まない（`trail_two_sided`）。
以下は設計時の記述（02:25）： 耳を外した地図。仮定は、n1 = F ++ U、n2 = (reverse_linelist F) ++ W（回転を除いて）、
F の途中の点に触れる Line は F のものだけ、U ++ W ≠ []、外した後のグラフが連結。新しい地図は
P' = P から途中の点を除く、L' = L から F の Line を除く、C' = (U ++ W) :: (C から n1, n2 を除く)。
済：U・W の両端（U が空なら y = z など）、|U ++ W| ≥ 2、頂点のまわりの関係の移し替え（外す向きつき Line のうち途中の点以外から出るのは f1 と reverse fm だけで、
それぞれ「出口」ex1・ex2 へ飛ばす、`reach_transfer`）。
残り：F が n1・n2 で連続すること（途中の点の次数 2 と、各 Circuit が l と reverse l を両方含まないことから）、
n1 と n2 が F 以外を共有しないこと（`same_face_bridge` と H' に橋がないことから）。

当初足りなかった土台：組合せ地図（向きつき Line、Circuit による「次」、点のまわりの回転）について、オイラー標数 χ ≤ 2、橋と面の関係、耳分解の存在。リスト上で一から作るか、math-comp の fourcolor（hypermap の genus・Euler・Jordan の形式化がある）を使うかの選択が必要。

### B の次の段階（設計、2026-12-01 01:40）

**段階 2：euler ⇒ 各成分が球面・入れ子が木**
1. グラフの到達可能性の決定手続き（BFS を燃料つきで定義し、`gconn` と一致することを証明）。公理を使わないために必要。
2. 連結成分への分割：点の列を成分ごとの列に分け、互いに素・覆う・成分内は連結・成分間に Line なし、を示す。
3. 各成分 K について、K の Line と K の Circuit（Circuit は連続する Line が点を共有するので 1 つの成分に収まる）が `MapOK` を満たすことを PLCA の条件から示し、`map_euler` を当てはめる。成分ごとの和をとって |P| + |C| ≤ |L| + 2k（k は成分の数）。
4. 成分・Area・外側を頂点、Circuit を辺とするグラフ H をつくり、PLCAconnected から H が連結であることを示す。`connected_edges` から k + |A| ≤ |C|。
5. euler（|P| + 2|A| = |L| + |C|）と合わせると |C| = k + |A| と |P| + |C| = |L| + 2k が出る。前者は H が木であること、後者は各成分で等号（球面）であること。

**段階 3：外せる部分の存在**
- H を外側を根とする木とみて、最も深い成分 K を取る。K の内側の面の Area は 1 Circuit だけで穴がない。
- K が単純閉路なら K ごと外す（add_loop の逆）。
- そうでなければ、K の内側の 2 つの面にはさまれ、外しても橋ができない極大な道（耳）を探す。候補を「両側が内側の面で、その 2 面がこの道だけを共有する」ものに絞り、存在は球面であること（段階 2 の等号）から背理法で示す：2 面が 2 本以上の道を共有するなら、片方を外すと残りが橋になり、`map_euler` の等号が崩れる。
- 古い PLCA2 の論文 Lemma 5.1 の証明（無限降下）を、この「橋ができると χ が 2 を超える」議論で置き換える方針。

**段階 4：外した式の条件と足し戻し**
- 外した式が constraints・consistency・vertex・connected・euler を満たすこと（euler は算術）。
- 同値性は「対象が回転・反転・並べ替えを除いて一致する」形（論文 Lemma 4.2 の条件）で定義し直してよい（ユーザー了承済み）。足し戻しはこの形で示す。

### 段階 4 の設計（2026-12-01 04:08）

**同値性の定義し直し（Lemma 4.2 の形）。** `listR R K K'`：K' を並べ替えると K と各要素が R で対応する。
X ≈' Y：P は並べ替え、L は `listR eq_ul`、C は `listR Rot`、A は `listR (listR Rot)`、o は Rot。
≈' が constraints・consistency・vertex・connected・euler を保つこと（と、目標2 のために埋め込みを保つこと）を示す。

**帰納法（|L| について）。** 段階 3 の外せる部分を外した X' は |L| が小さく、条件と euler を満たす。帰納法の仮定で I で作れる Y' ≈' X' が得られ、
Y' に I の構成子を 1 回使った Y が Y ≈' X になる。
- 単純閉路の場合：k = 1 なら X は single_loop と同値（基底）。k ≥ 2 なら add_loop（新しい Circuit はリストとして一致しなくてよい）。
- 耳の場合：add_inline（F が 1 本）か add_inpath（2 本以上）。y = z なら add_inpath で lyz = []。

**注意点：I の構成子は、分ける Circuit（lxy ++ lyz ++ lzx）が Y' の Area にリストとしてそのまま入っていることを要求する。**
Y' の対応する Circuit m' は U ++ W の勝手な回転で、lyz（単独な側の残り）が m' の中で途切れているかもしれない。次のように解決できる：
- 両側とも単独なら、lyz を U と W のどちらにも選べる（耳の向きを逆にすればよい）。m' のどの回転でも、U と W の少なくとも一方は途切れずに並んでいる。
- 片側（n1）が単独でない c0 のときは、成分のすべての Line が c0 に接している（`map_cases` でそうなる場合だけ）。このとき W の各 Line の逆は c0 = F ++ U の U 側にあることになり、
  「n1 と n2 は F 以外を共有しない」に反するので、W = []。lyz = [] は途切れようがない（y = z で add_inpath）。
  この結論は `map_cases`・`stage3` の結論に直接入れた（2026-12-01 04:08：(n1 ≠ c0 ∧ n2 ≠ c0) ∨ (n1 = c0 ∧ W = []) ∨ (n2 = c0 ∧ U = [])）。

**4.1 の一部 済（2026-12-01 04:09、`PLCAeq2.v`、公理なし）：** `listR`・`PLCAeq2` の定義と、listR の基本（cons・app・並べ替え・長さ・対応する要素を取り出す `listR_in`）。
B の帰納法の中では ≈' に条件の保存則は要らない（Y' ≈' X' から I の構成子の前提を移すのと、Y ≈' X をリストの対応で示すだけ）。保存則は目標2（埋め込みの保存）のときに示す。

**4.2 の方針変更（2026-12-01 11:40）：** MapEuler.v に `PreMap`（MapOK から連結性を除いたもの）を追加し、EarDelete.v の仮定を PreMap に弱めた。
`ear_delete_pre`：耳を外した地図は（連結性なしで）PreMap を満たす。`ear_delete_ok` はこれと連結性から出る。
これで耳の手術を成分ごとではなく式全体にそのまま当てはめられ、consistency の多く（PL・LP・LC・CL・Circuit・DistinctP/L/C）と頂点条件が PreMap から出る。
**4.2 進捗（2026-12-01 11:45、`Reduce.v`、公理なし）：** 外した式の定義（P2・L2・C2・A2、a1' = m :: (a1 − n1)）。
`PM2`（PreMap）、`CS2`（consistency の 14 項目）、`CT2`（constraints）、`VX2`（vertex）、`EU2`（euler）、`CN2`（connected、写像 φ で導出を移す）済。
まとめて `reduce_condition`：耳を外した式は平面性条件をすべて満たす（2026-12-01 11:48）。
**4.3 進捗（2026-12-01 12:00、公理なし）：** `ReAddBase.v` の `extract`（≈' から m と a1' に対応する m'・a' を Y' から取り出す）、
`ReAdd.v` の `readd_path`（F が 2 本以上で、m' = U2 ++ W ++ U1・U = U1 ++ U2・U ≠ [] のとき、Y' に add_inpath を使った式は元の式と ≈'）。
`readd_inline`（F が 1 本のとき add_inline）、`ReAddLoop.v` の `readd_loop`（単純閉路の成分を add_loop で足し戻す）と `base_loop`（成分が 1 つで単純閉路なら single_loop と ≈'）も済（2026-12-01 12:04、公理なし）。
`ReduceLoop.v`：単純閉路の成分（Circuit は c0 と g だけ、g は単独、c0 は a0 ≠ [c0] に属する）をまるごと外した式も平面性条件を満たす（`reduce_loop_condition`、2026-12-01 11:51、公理なし）。Stage4.v に `plca_premap`（式全体が PreMap）と `global_out` を追加。
**4.5 済・B 完了（2026-12-01 12:17、`Realize.v`、公理なし）：** `PLCA_realizable`：PLCAplanarity_condition X（constraints・consistency・vertex・connected・euler）ならば、I で作れる Y があって Y ≈' X（PLCAeq2）。
|L| についての強い帰納法（`PLCA_realizable_n`）。`stage3` の場合分けごとに：
- 耳で両側とも c0 でない：両側とも単独なので a1 = [n1]。`ear_step` が `extract` の m' の形（`rot_shape`：U が途切れずに並ぶか W が並ぶか）と F の形（`F_shape`：1 本か 2 本以上）で readd_inline / readd_path / その逆向き版を選ぶ。
- 耳で n1 = c0・W = []：`ear_c0`。n1 は outermost でない（outermost は単純な道なので点が重複しない（`o_nodup`）が、W = [] だと y = z で F ++ U に y が 2 度出る）。CA から a1 を取って `ear_step`。
- 耳で n2 = c0・U = []：`ear_rev` で耳の向きを入れ替えて前の場合へ（P'・L'・C' は向きを入れ替えても同じ）。
- 単純閉路で o がこの成分にある：c0 = o で `base_loop`。そうでなければ c0 の Area a0（a0 ≠ [c0]）を取り、`reduce_loop_condition`・帰納法・`readd_loop`。
- |L| が減ること：`ear_L_lt`（F の Line が消える）、`L3_lt`（成分の Line が消える）。
逆向き（I で作れる式と ≈' な式が条件を満たす）は、≈' が条件を保つことを示せば出る（未着手。目標2 の埋め込みの保存と合わせて扱う）。
**4.2 の作業項目（外した式 X' が条件と euler を満たす）：** X' = (P' P F, L' L F, (U ++ W) :: C − {n1, n2}, A', o)、
A' = (m :: (a1 − n1)) :: (A − {a1, [n2]})（a1 は n1 の Area、n2 は単独、m = U ++ W）。
- constraints：m は閉じた trail で長さ 3 以上（向きを無視して同じ Line を 2 度通らない閉じた walk は trail、長さ 2 なら同じ Line の往復になり two_sided に反する）。
  Area の条件：同じ Area の異なる Circuit は別の成分にある（H が木なので重複辺がない：重複辺を 1 本除いても連結で connected_edges に反する）ので、m と a1 の他の Circuit は点を共有しない。
  → m が閉じた trail で長さ 3 以上：済（2026-12-01 04:10、`Stage4.v` の `m_trail`、公理なし。`walk_trail` を使う）。
  → 同じ Area の異なる Circuit は別の成分：済（2026-12-01 04:11、`Stage4.v` の `same_area_comp`、公理なし。Components.v に `H_bound`・`H_conn` を追加）。
- consistency の 14 項目：K の部分は ear_data の ed_map（MapOK）から、他の成分はそのまま。o ≠ n1, n2、m は o の回転でない、DistinctC は Line の共有から。
- vertex：K の点は ed_map の頂点条件（Cr r 上）を C' 全体へ移す（他の成分の Circuit は K の Line を含まない）。他の点はそのまま。
- connected（方針更新 2026-12-01 04:13）：X の object から X' の object への写像 φ を作り、PLCAconnect の導出を移す。
  残る object はそのまま、途中の点と F の Line は point y、n1・n2・[n2] は circuit m、a1 は a1' = m :: (a1 − n1) へ。
  各構成子の場合：F の Line に乗る点は途中の点か y・z（z と y は K' の Line でつながる）、F の Line を含む Circuit は n1・n2、
  U・W の Line は m に含まれ、a1 の Circuit は a1' に含まれる。X' のどの object も φ の像なので、X の connected から X' の connected が出る。
  K' の性質は成分のリスト（Pr r, Lr r, Cr r）上で得ているので、全体のリスト（P' P F など）へ移す補題も要る。
- euler：算術。
**作業の分け方：** (4.1) ≈' の定義と保存則、(4.2) 外した X' が条件と euler を満たすこと、(4.3) Y' 上で lxy・lyz・lzx を選んで I の構成子を使い Y ≈' X を示す、(4.4) 基底（single_loop）、(4.5) |L| についての帰納法でまとめる。

## C・D の分析と B 以降の進め方（2026-12-01 03:48）

**埋め込みは線分のまま（折れ線には緩めない）。**

**C の方針：正の向きの三角形分割を不変条件にする（Fáry の古典的証明の順）。** I の構成順で「各面が凸」を保つ案は、
穴のある Area・y = z の add_inpath・同じ点を 2 度通る面が凸にならないこと、構成の順と結ぶ 2 点を選べないことから成り立たない。代わりに：
- 全 Circuit の巻き数の和は 0（各 Line が両向きで打ち消す、代数だけ）。三角形分割で内側の三角形がすべて正の向きなら、各三角形の巻き数は 0 か 1、和が外周の内側で 1 なので、重なりがないことが和の計算だけから出る。三角形は凸なので連結性も自明。
- 手順：(1) 条件と euler を満たす PLCA を、外周が三角形の単純な三角形分割に拡張（組合せ）。(2) 次数 5 以下の内側の点を外し、穴を分割し直して帰納法、外した点を穴の kernel に戻す（周りの三角形がすべて正の向き＝有理数の不等式）。(3) 足した Line・Point を外して元に戻す（巻き数は和、連結性は共有辺をまたぐので局所的）。
- これは「条件 ∧ euler ⇒ 埋め込み」を直接示し、C は A と合わせて出る。
- 難点：三角形分割への拡張（重複 Line・輪を作らない）、穴の分割し直しで既存の Line と重ならない対角線の選び方、5 角形以下の多角形の kernel の補題。

**D の方針（暫定）：** B があるので、D は「埋め込み ⇒ euler」（目標2 の ⇐）に帰着する。`PLCA_euler_le` があるので、幾何で示すのは ≥ の向き（各成分が球面、成分と Area のグラフが木）。Circuit が実際の面の境界であることの導出に、多角形版 Jordan（連結性の部分）が要る見込み。

**進め方（ユーザー決定）：**
1. B を完了する。
2. 幾何の土台のうち、Jordan 以外（巻き数の和・線分をまたぐと ±1・巻き数は図形に触れない折れ線に沿って一定、など）を進める。
3. C を上の方針で進める。Jordan を避けられないと判断した時点で土台に戻って Jordan を実装し、C を続ける。
4. その後、土台の状況をもとに D を再検討する。

## 未移植（`wip/`）

PLCA2 由来で、機械変換だけでは通っていない参照用のファイル（git 管理外）。2026-12-01 12:22 に、B の証明で置き換わった 8 ファイル
（MergeArea.v・MAconnected.v・MAconsistency.v・MAeuler.v・MAexists.v・MAplanarity.v・PLCAplanarInOut.v・IPLCArealizability.v）を削除した。
旧版の |A| についての帰納法（Area を合わせる MA_Relation）は、Realize.v の |L| についての帰納法（耳・単純閉路を外す）で置き換えた。元のファイルは PLCA2 に残っている。

| ファイル | 残す理由 |
|---|---|
| PLCAequivalence.v | `PLCAeq_planar`（同値な式も条件を満たす）。≈' について同じことを示せば `IPLCA_validity` の ← 向きが出るので、その参考（定義部分は `theories/PLCAequiv.v` に取り出し済み） |
| PLCAequivalenceIso.v | 旧来の同値性と、対象ごとの対応（≈' に近い形）の行き来。目標2で ≈' から埋め込みの保存を引き出すときの参考 |
| PLCAsubdivision.v | admit なしの小さい補題（各 Line の両向きを含む Circuit・Area がある）。今の証明では未使用 |

Rocq 9 で最初に止まる箇所：PLCAequivalence.v 259 行（bullet）。

## ビルド

```
rocq makefile -f _CoqProject -o Makefile
make
rocq c -Q theories PLCA Assumptions.v
rocq c -Q theories PLCA tests/Examples.v
rocq c -Q theories PLCA tests/Triangle.v
rocq c -Q theories PLCA tests/TwoSquares.v
```

## 移植方法（記録）

PLCA2 の .v を、次の機械的な変換で Rocq 9 向けにした（変換スクリプトは役目を終えたので削除済み）。

- `Require Import List Arith Omega ...` → `From Stdlib Require Import ... Lia` / `From PLCA Require Import ...`
- `omega` → `lia`、`elimtype False` → `exfalso`
- セクション外の `Hint` → `#[export] Hint ... : core`（セクション内は 8.4 同様ローカル）
- 各ファイル先頭で `theories/Compat84.v` を読み込む：Rocq 9 で消えた算術補題名（`plus_comm`, `plus_assoc`, `le_trans` など）を 8.4 と同じ型で `lia` により再証明したもの。公理は追加していない
- 手修正 1 件：PLCAconstraints.v の `simpl Hle` → `simpl in Hle`

以後 `theories/` は直接編集している。

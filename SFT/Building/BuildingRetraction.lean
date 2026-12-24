import SFT.Building.PairCoretraction

/-!
# The coretraction of a building with several necks

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.2 and 8.3, Theorem 8.5; *Polyfold and SFT Notes II* (arXiv 1808.04939),
Theorem 3.53 for one interface, Theorem 2.8 for the nodes; blueprint for the stable buildings, 7.3 and 7.4.

On the space of the triples `x = (r, a, ũ)` of `BuildingGlue.lean`, `r = (r_m)` at the interfaces, `a_e` at the nodal pairs inside the floors, the coretraction `τ` replaces
`ũ` at every pair with a nonzero gluing parameter by the element with the same glued map and vanishing anti-glued part: the coretraction of the orbit chapter at the
interface pairs, `f(a, w)` at the nodal pairs.  All pairs are treated at once.  With `R = φ(|a|)` the map changes only on the discs of the glued pairs, for `s > R/2 - 1`.

## Main definitions

* `nodeL e`, `nodeR e`, `pairPt (j, b)`: the two points of a pair `j`; `disc 𝔅 z`: the closed disc at `z`; `pairGl x j`: the gluing parameter of `j`.
* `extIf`, `extNd`: operators which extend a pair of functions on the two discs by zero.
* **`tau`**, **`tauDom`**: the coretraction and its domain: `|a_e| < 1/4`, and at every interface pair the reading of `x` lies in the domain of the coretraction of the
  orbit chapter; `r ≥ 0`.
* **`tauRet`**: `τ` as an sc-smooth retraction on the partial quadrant `{r ≥ 0}`.
* `glueAt x q`: the glued map at the image of the point `q` of the floors; `OffGlued x q`: `q` lies in no disc of a pair with nonzero gluing parameter.

## Main results

* **`isRelOpen_tauDom`**, `mem_tauDom_zero`, `exists_tauDom_of_small`: the domain is relatively open and contains `{r = 0, |a_e| < 1/4}`.
* `mapOf_tau_lower`, `mapOf_tau_upper`, `mapOf_tau_nodeL`, `mapOf_tau_nodeR`: the map after `τ` on the discs.
* **`mapOf_tau_low`**, **`mapOf_tau_offGlued`**: `τ` does not change the map for `s ≤ R/2 - 1` and off the discs of the glued pairs.
* **`tau_mem`**, **`tau_tau`**, **`isScSmooth_tau`**: `τ` maps its domain to itself, `τ ∘ τ = τ`, and `τ` is sc-smooth.
* **`glPar_tau`**, `gluePar_tau`, `norm_glPar_lt_quarter`: the gluing parameters do not change, and `|a| < 1/4` at all pairs.
* **`glueAt_tau`**: `⊕̄ ∘ τ = ⊕̄`, at all points of the domain of the plumbing which are not punctures.
* **`tau_congr`**, **`eq_of_glueAt_eq`**: `r`, the gluing parameters, the angles at the interfaces with `r_m = 0` and the glued map determine `τ(x)`, up to integers added to
  the real representatives of the angles.
* **`anchorLevel_tau`**: the levels at anchors off the discs do not change.
* **`exists_tau_ellipsoid`**: an example with one interface pair and `0 < r`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.General
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

local notation "β₀" => Real.smoothTransition

noncomputable section

namespace SFT

open BuildingDisks NodedSurface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}

/-! ## 1. The discs and the operators at the pairs -/

section Pairs

/-- The first point of a nodal pair inside a floor. -/
def nodeL (e : FloorNode B) : (NodedSurface.sigma Y).S := (Quot.out e.1).1

/-- The second point of a nodal pair inside a floor. -/
def nodeR (e : FloorNode B) : (NodedSurface.sigma Y).S := (Quot.out e.1).2

lemma node_mk (e : FloorNode B) : s(nodeL e, nodeR e) = e.1 := Quot.out_eq e.1

lemma node_mem (e : FloorNode B) : s(nodeL e, nodeR e) ∈ (NodedSurface.sigma Y).nodes := (node_mk e).symm ▸ e.2.1

lemma nodeL_mem (e : FloorNode B) : nodeL e ∈ e.1 := node_mk e ▸ Sym2.mem_mk_left _ _

lemma nodeR_mem (e : FloorNode B) : nodeR e ∈ e.1 := node_mk e ▸ Sym2.mem_mk_right _ _

lemma nodeL_notMem (e : FloorNode B) : nodeL e ∉ B.punct := e.2.2 _ (nodeL_mem e)

lemma nodeR_notMem (e : FloorNode B) : nodeR e ∉ B.punct := e.2.2 _ (nodeR_mem e)

/-- The closed disc at a point. -/
abbrev BuildingDisks.disc (𝔅 : BuildingDisks B) (z : (NodedSurface.sigma Y).S) : Set (NodedSurface.sigma Y).S := (𝔅.chart z).symm '' closedBall 0 1

/-- The points of the pairs. -/
def pairPt : (IfacePair B ⊕ FloorNode B) × Bool → (NodedSurface.sigma Y).S
  | (.inl z, false) => z.1.1
  | (.inl z, true) => z.1.2
  | (.inr e, false) => nodeL e
  | (.inr e, true) => nodeR e

lemma iface_punct (z : IfacePair B) : z.1.1 ∈ B.punct ∧ z.1.2 ∈ B.punct := ⟨Or.inl (Or.inr ⟨_, z.2⟩), Or.inr (Or.inr ⟨_, z.2⟩)⟩

theorem pairPt_injective {k : ℕ} {δ₀ : OrbitsStar H → ℝ} (hB : B.IsBuilding k δ₀) : Injective (pairPt (B := B)) := by
  have hi := PEnd.pt_injective hB
  have hn : ∀ {e e' : FloorNode B} {x}, x ∈ e.1 → x ∈ e'.1 → e = e' := fun {e e'} {x} h h' =>
    Subtype.ext ((NodedSurface.sigma Y).disjoint _ e.2.1 _ e'.2.1 x h h')
  have hd : ∀ e : FloorNode B, nodeL e ≠ nodeR e := fun e h =>
    (NodedSurface.sigma Y).not_diag _ (node_mem e) (Sym2.mk_isDiag_iff.2 h)
  rintro ⟨a, b⟩ ⟨a', b'⟩ h
  rcases a with z | e <;> rcases a' with z' | e' <;> cases b <;> cases b' <;> simp only [pairPt] at h
  · have := @hi (.inl z) (.inl z') h; simp_all
  · have := @hi (.inl z) (.inr (.inl z')) h; simp_all
  · have := @hi (.inr (.inl z)) (.inl z') h; simp_all
  · have := @hi (.inr (.inl z)) (.inr (.inl z')) h; simp_all
  · exact absurd (iface_punct z).1 (h ▸ nodeL_notMem e')
  · exact absurd (iface_punct z).1 (h ▸ nodeR_notMem e')
  · exact absurd (iface_punct z).2 (h ▸ nodeL_notMem e')
  · exact absurd (iface_punct z).2 (h ▸ nodeR_notMem e')
  · exact absurd (iface_punct z').1 (h ▸ nodeL_notMem e)
  · exact absurd (iface_punct z').2 (h ▸ nodeL_notMem e)
  · exact absurd (iface_punct z').1 (h ▸ nodeR_notMem e)
  · exact absurd (iface_punct z').2 (h ▸ nodeR_notMem e)
  · rw [hn (nodeL_mem e) (h ▸ nodeL_mem e')]
  · obtain rfl := hn (nodeL_mem e) (h ▸ nodeR_mem e')
    exact absurd h (hd e)
  · obtain rfl := hn (nodeR_mem e) (h ▸ nodeL_mem e')
    exact absurd h.symm (hd e)
  · rw [hn (nodeR_mem e) (h ▸ nodeR_mem e')]

theorem pairPt_mem : ∀ q, pairPt (B := B) q ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts
  | (.inl z, false) => Or.inl (iface_punct z).1
  | (.inl z, true) => Or.inl (iface_punct z).2
  | (.inr e, false) => Or.inr ⟨_, e.2.1, nodeL_mem e⟩
  | (.inr e, true) => Or.inr ⟨_, e.2.1, nodeR_mem e⟩

variable (𝔅 : BuildingDisks B) (hB : B.IsBuilding 3 (δ.δ 0).δ)

include hB in
theorem disc_disjoint {q q' : (IfacePair B ⊕ FloorNode B) × Bool} (h : q ≠ q') : Disjoint (𝔅.disc (pairPt q)) (𝔅.disc (pairPt q')) :=
  𝔅.disjoint_disc (pairPt_mem q) (pairPt_mem q') fun e => h (pairPt_injective hB e)

variable (N)

theorem exists_extI (L : BaseLoops B N) (z : IfacePair B) : ∃ T : ScOperator (WeightedOrbit.sc (ifaceOrb δ L hB z)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)),
    ∀ h, (∀ p : ℝ × ℝ, 0 ≤ p.1 →
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) (T 0 h) = β₀ p.1 • valP h (upP p) ∧
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) (T 0 h) = β₀ p.1 • valN h (dnP p)) ∧
      ∀ q, q ∉ 𝔅.disc z.1.1 → q ∉ 𝔅.disc z.1.2 → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q (T 0 h) = 0 := by
  have m1 := (mem_pts_iff hB).2 (Or.inl (iface_punct z).1)
  have m2 := (mem_pts_iff hB).2 (Or.inl (iface_punct z).2)
  obtain ⟨T, hT⟩ := exists_pairExt (N := N) (𝔅.isDisk hB m1) (𝔅.isDisk hB m2) m1 m2
    (disc_disjoint 𝔅 hB (q := (.inl z, false)) (q' := (.inl z, true)) (by simp)) (w := (ifaceOrb δ L hB z).δ) (ifaceOrb δ L hB z).δ_pos.le (ifaceOrb δ L hB z).δ_mono
    (fun m => rfl) (fun m => (congrArg (δ.δ m).δ (hB.orbit_iface _ _ z.2))) (by norm_num)
  exact ⟨T, fun h => ⟨(hT h).1, fun q h1 h2 => (hT h).2 q (Or.inl h1) (Or.inl h2)⟩⟩

theorem exists_extN (e : FloorNode B) : ∃ T : ScOperator (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)),
    ∀ (b : Tgt N) (h : (orbitSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0), (∀ p : ℝ × ℝ, 0 ≤ p.1 →
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) (T 0 (b, h)) = β₀ p.1 • nodeX b h p ∧
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) (T 0 (b, h)) = β₀ p.1 • nodeY b h p) ∧
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 (nodeL e) (T 0 (b, h)) = b ∧
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 (nodeR e) (T 0 (b, h)) = b ∧
      ∀ q, q ∉ 𝔅.disc (nodeL e) → q ∉ 𝔅.disc (nodeR e) → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q (T 0 (b, h)) = 0 := by
  have hD : s(nodeL e, nodeR e) ∈ (endSystem δ hB).D := ⟨node_mem e, fun z hz => by rw [node_mk] at hz; exact e.2.2 z hz⟩
  exact exists_nodeExt (N := N) (𝔅.isDisk hB ((endSystem δ hB).mem_pts_left hD)) (𝔅.isDisk hB ((endSystem δ hB).mem_pts_right hD)) hD
    (disc_disjoint 𝔅 hB (q := (.inr e, false)) (q' := (.inr e, true)) (by simp)) (w := δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)
    (fun m => (congrArg (δ.δ m).δ ((hB.orbit_none _).2 (nodeL_notMem e))).symm) (fun m => (congrArg (δ.δ m).δ ((hB.orbit_none _).2 (nodeR_notMem e))).symm) (by norm_num)

variable {N}

/-- Extension by zero from the discs of an interface pair. -/
def extIf (L : BaseLoops B N) (z : IfacePair B) : ScOperator (WeightedOrbit.sc (ifaceOrb δ L hB z)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) :=
  (exists_extI N 𝔅 hB L z).choose

variable (N) in
/-- Extension from the discs of a nodal pair. -/
def extNd (e : FloorNode B) : ScOperator (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) ((endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) :=
  (exists_extN N 𝔅 hB e).choose

variable {𝔅 hB}

theorem extIf_spec {L : BaseLoops B N} {z : IfacePair B} (h : (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0) : (∀ p : ℝ × ℝ, 0 ≤ p.1 →
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) (extIf 𝔅 hB L z 0 h) = β₀ p.1 • valP h (upP p) ∧
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) (extIf 𝔅 hB L z 0 h) = β₀ p.1 • valN h (dnP p)) ∧
      ∀ q, q ∉ 𝔅.disc z.1.1 → q ∉ 𝔅.disc z.1.2 → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q (extIf 𝔅 hB L z 0 h) = 0 :=
  (exists_extI N 𝔅 hB L z).choose_spec h

theorem extNd_spec {e : FloorNode B} (w : (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0) : (∀ p : ℝ × ℝ, 0 ≤ p.1 →
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) (extNd N 𝔅 hB e 0 w) = β₀ p.1 • nodeX w.1 w.2 p ∧
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) (extNd N 𝔅 hB e 0 w) = β₀ p.1 • nodeY w.1 w.2 p) ∧
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 (nodeL e) (extNd N 𝔅 hB e 0 w) = w.1 ∧
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 (nodeR e) (extNd N 𝔅 hB e 0 w) = w.1 ∧
      ∀ q, q ∉ 𝔅.disc (nodeL e) → q ∉ 𝔅.disc (nodeR e) → (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 q (extNd N 𝔅 hB e 0 w) = 0 :=
  (exists_extN N 𝔅 hB e).choose_spec w.1 w.2

end Pairs

/-! ## 2. The coretraction -/

section Tau

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- An averaging coordinate near the orbit of an interface pair. -/
def ifAvg (z : IfacePair B) : AveragingCoordinate (orbitLoop (mem_ifaceOrb δ L hB z)) :=
  ((ifaceOrb δ L hB z).toEmbeddedOrbit.nonempty_averagingCoordinate (mem_ifaceOrb δ L hB z)).some

/-- A good radius for `ifAvg`. -/
def ifRad (z : IfacePair B) : ℝ := (ifAvg L hB z).exists_goodRadius.choose

lemma ifRad_good (z : IfacePair B) : (ifAvg L hB z).GoodRadius (ifRad L hB z) := (ifAvg L hB z).exists_goodRadius.choose_spec

/-- The coordinates `((r_m, c^x, c^y, m, ϑ), h)` at an interface pair. -/
def ifIn (z : IfacePair B) (x : (GSp δ hB N) 0) :
    (coreSc N (ifaceOrb δ L hB z).δ (ifaceOrb δ L hB z).δ_pos.le (ifaceOrb δ L hB z).δ_mono) 0 :=
  ((x.1 (ifaceIdx hB z), ifPar hB z x.2.2), ifaceH 𝔅 L hB z x.2.2)

/-- The new coordinates at an interface pair. -/
def ifOut (z : IfacePair B) (x : (GSp δ hB N) 0) : W4 × (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0 :=
  ifCo (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) (x.1 (ifaceIdx hB z)) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2)

/-- The coordinates `(b, h)` at a nodal pair. -/
def ndIn (e : FloorNode B) (x : (GSp δ hB N) 0) : (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0 :=
  (mapOf δ 𝔅 L hB x.2.2 (nodeL e), nodeH 𝔅 L hB (node_mem e) (nodeL_notMem e) x.2.2)

/-- The new coordinates at a nodal pair. -/
def ndOut (e : FloorNode B) (x : (GSp δ hB N) 0) : (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0 := nodeCo hβ (x.2.1 e) (ndIn 𝔅 L hB e x)

/-- The map part of the coretraction. -/
def tauV (x : (GSp δ hB N) 0) : (ZSp δ hB N) 0 :=
  haveI := hB.fintypeFree
  ZSp.mk (fun z => (ifOut hβ 𝔅 L hB z x).1, (ZSp.par x.2.2).2)
    (ZSp.rest x.2.2 + ∑ z, extIf 𝔅 hB L z 0 ((ifOut hβ 𝔅 L hB z x).2 - ifaceH 𝔅 L hB z x.2.2) + ∑ e, extNd N 𝔅 hB e 0 (ndOut hβ 𝔅 L hB e x - ndIn 𝔅 L hB e x))

/-- **The coretraction `τ`**: it does not change `(r, a)`; at the interface pairs it is the coretraction of the orbit chapter, at the nodal pairs inside the floors
`f(a_e, ⊕_{a_e} ·)`, and it does not change the map elsewhere. -/
def tau (x : (GSp δ hB N) 0) : (GSp δ hB N) 0 := (x.1, x.2.1, tauV hβ 𝔅 L hB x)

@[simp] lemma tau_r (x : (GSp δ hB N) 0) : (tau hβ 𝔅 L hB x).1 = x.1 := rfl
@[simp] lemma tau_a (x : (GSp δ hB N) 0) : (tau hβ 𝔅 L hB x).2.1 = x.2.1 := rfl
lemma tau_v (x : (GSp δ hB N) 0) : (tau hβ 𝔅 L hB x).2.2 = tauV hβ 𝔅 L hB x := rfl

lemma par_tauV (x : (GSp δ hB N) 0) : ZSp.par (tauV hβ 𝔅 L hB x) = (fun z => (ifOut hβ 𝔅 L hB z x).1, (ZSp.par x.2.2).2) := ZSp.par_mk _ _

lemma rest_tauV (x : (GSp δ hB N) 0) : haveI := hB.fintypeFree
    ZSp.rest (tauV hβ 𝔅 L hB x) = ZSp.rest x.2.2 + ∑ z, extIf 𝔅 hB L z 0 ((ifOut hβ 𝔅 L hB z x).2 - ifaceH 𝔅 L hB z x.2.2) +
      ∑ e, extNd N 𝔅 hB e 0 (ndOut hβ 𝔅 L hB e x - ndIn 𝔅 L hB e x) := ZSp.rest_mk _ _

/-- The open set which cuts out the domain of `τ`. -/
def tauOpen : Set ((GSp δ hB N) 0) :=
  {x | x ∈ glueOpen hB ∧ (∀ e, ‖x.2.1 e‖ < 1 / 4) ∧ ∀ z, ifIn 𝔅 L hB z x ∈ coreNhd N (ifaceOrb δ L hB z).δ (ifaceOrb δ L hB z).δ_pos.le (ifaceOrb δ L hB z).δ_mono
    hβ (contDiff_orbitLoop (mem_ifaceOrb δ L hB z)) (ifRad_good L hB z) (ifaceOrb δ L hB z).k (ifaceOrb δ L hB z).T}

/-- **The domain of `τ`**, a relatively open subset of the partial quadrant `{r ≥ 0}`. -/
def tauDom : Set ((GSp δ hB N) 0) := tauOpen hβ 𝔅 L hB ∩ {x | ∀ m, 0 ≤ x.1 m}

variable {hβ 𝔅 L hB} {x : (GSp δ hB N) 0}

lemma mem_glueDom_of_tauDom (hx : x ∈ tauDom hβ 𝔅 L hB) : x ∈ glueDom hB := ⟨hx.1.1, hx.2⟩

lemma ifOut_zero {z : IfacePair B} (h : x.1 (ifaceIdx hB z) = 0) : ifOut hβ 𝔅 L hB z x = (ifPar hB z x.2.2, ifaceH 𝔅 L hB z x.2.2) := by
  rw [ifOut, h, ifCo_zero]

lemma mem_corePar (hx : x ∈ tauDom hβ 𝔅 L hB) (z : IfacePair B) : (x.1 (ifaceIdx hB z), ifPar hB z x.2.2) ∈ corePar (ifaceOrb δ L hB z).T := (hx.1.2.2 z).1.1

/-- **At `r = 0`, `a = 0`** the map `τ` is the identity. -/
theorem tau_zero (h : ∀ z, x.1 (ifaceIdx hB z) = 0) (h' : x.2.1 = 0) : tau hβ 𝔅 L hB x = x := by
  let _ := hB.fintypeFree
  have h1 : tauV hβ 𝔅 L hB x = x.2.2 := by
    rw [tauV]
    refine ZSp.ext (Prod.ext (funext fun z => ?_) rfl) ?_
    · rw [ZSp.par_mk]; simp only; rw [ifOut_zero (h z)]; rfl
    · rw [ZSp.rest_mk, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero, add_zero]
      · intro e _
        rw [ndOut, h', Pi.zero_apply, nodeCo_zero, sub_self, map_zero]
      · intro z _
        rw [ifOut_zero (h z), sub_self, map_zero]
  exact Prod.ext rfl (Prod.ext rfl h1)

/-! ### The values -/

/-- The value of the correction term in a disc of an interface pair. -/
lemma mapOf_tau (y : (NodedSurface.sigma Y).S) : haveI := hB.fintypeFree
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) y = (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (ZSp.rest x.2.2) +
      ∑ z, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (extIf 𝔅 hB L z 0 ((ifOut hβ 𝔅 L hB z x).2 - ifaceH 𝔅 L hB z x.2.2)) +
      ∑ e, (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (extNd N 𝔅 hB e 0 (ndOut hβ 𝔅 L hB e x - ndIn 𝔅 L hB e x)) +
      stdMap 𝔅 L (ZSp.par (tauV hβ 𝔅 L hB x)) y := by
  let _ := hB.fintypeFree
  rw [mapOf_eq]
  refine congrArg (· + _) ?_
  conv_lhs => rw [tauV, ZSp.rest_mk]
  rw [map_add, map_add, map_sum, map_sum]

lemma tShift_injective {N : ℕ} (c : ℝ) : Injective (tShift c : Tgt N → Tgt N) := fun _ _ h =>
  Prod.ext (add_right_cancel (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

lemma valP_sub_sc {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (w w' : (orbitSc N δ h0 hmono) 0) (z : Neck.HalfP) : valP (w - w') z = valP w z - valP w' z :=
  eq_sub_of_add_eq (by rw [← valP_add_sc, sub_add_cancel])

lemma valN_sub_sc {N : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} (w w' : (orbitSc N δ h0 hmono) 0) (z : Neck.HalfN) : valN (w - w') z = valN w z - valN w' z :=
  eq_sub_of_add_eq (by rw [← valN_add_sc, sub_add_cancel])

/-- The terms of the other interface pairs vanish on the discs of a pair. -/
lemma ev_extIf_of_mem {q : (IfacePair B ⊕ FloorNode B) × Bool} {y : (NodedSurface.sigma Y).S} (hy : y ∈ 𝔅.disc (pairPt q)) {z : IfacePair B} (hz : q.1 ≠ .inl z)
    (h : (WeightedOrbit.sc (ifaceOrb δ L hB z)) 0) : (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (extIf 𝔅 hB L z 0 h) = 0 :=
  (extIf_spec h).2 y
    (fun h' => Set.disjoint_left.1 (disc_disjoint 𝔅 hB (q := q) (q' := (.inl z, false)) fun e => hz (congrArg Prod.fst e)) hy h')
    (fun h' => Set.disjoint_left.1 (disc_disjoint 𝔅 hB (q := q) (q' := (.inl z, true)) fun e => hz (congrArg Prod.fst e)) hy h')

lemma ev_extNd_of_mem {q : (IfacePair B ⊕ FloorNode B) × Bool} {y : (NodedSurface.sigma Y).S} (hy : y ∈ 𝔅.disc (pairPt q)) {e : FloorNode B} (hz : q.1 ≠ .inr e)
    (h : (nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0) : (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (extNd N 𝔅 hB e 0 h) = 0 :=
  (extNd_spec h).2.2.2 y
    (fun h' => Set.disjoint_left.1 (disc_disjoint 𝔅 hB (q := q) (q' := (.inr e, false)) fun e => hz (congrArg Prod.fst e)) hy h')
    (fun h' => Set.disjoint_left.1 (disc_disjoint 𝔅 hB (q := q) (q' := (.inr e, true)) fun e => hz (congrArg Prod.fst e)) hy h')

/-- On the discs of an interface pair only the term of this pair is present. -/
lemma mapOf_tau_iface {z : IfacePair B} {b : Bool} {y : (NodedSurface.sigma Y).S} (hy : y ∈ 𝔅.disc (pairPt (.inl z, b))) :
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) y = mapOf δ 𝔅 L hB x.2.2 y +
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (extIf 𝔅 hB L z 0 ((ifOut hβ 𝔅 L hB z x).2 - ifaceH 𝔅 L hB z x.2.2)) +
      (stdMap 𝔅 L (ZSp.par (tauV hβ 𝔅 L hB x)) y - stdMap 𝔅 L (ZSp.par x.2.2) y) := by
  rw [mapOf_tau, mapOf_eq, Finset.sum_eq_single z, Finset.sum_eq_zero]
  · abel
  · exact fun e _ => ev_extNd_of_mem hy (by simp) _
  · exact fun z' _ hz' => ev_extIf_of_mem hy (fun h => hz' (Sum.inl_injective h).symm) _
  · exact fun h => absurd (Finset.mem_univ _) h

/-- On the discs of a nodal pair only the term of this pair is present. -/
lemma mapOf_tau_node {e : FloorNode B} {b : Bool} {y : (NodedSurface.sigma Y).S} (hy : y ∈ 𝔅.disc (pairPt (.inr e, b))) :
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) y = mapOf δ 𝔅 L hB x.2.2 y +
      (endSystem δ hB).ev (ℝ × RN N) (by norm_num) 0 y (extNd N 𝔅 hB e 0 (ndOut hβ 𝔅 L hB e x - ndIn 𝔅 L hB e x)) := by
  have hs : ∀ m : NPar B, stdMap 𝔅 L m y = 0 := fun m => stdMap_of_notMem m fun z hz h => by
    refine Set.disjoint_left.1 (𝔅.disjoint_disc (pairPt_mem (.inr e, b)) (Or.inl hz) fun h' => ?_) hy h
    subst h'
    cases b
    · exact nodeL_notMem e hz
    · exact nodeR_notMem e hz
  rw [mapOf_tau, mapOf_eq, hs, hs, Finset.sum_eq_zero, Finset.sum_eq_single e]
  · abel
  · exact fun e' _ he' => ev_extNd_of_mem hy (fun h => he' (Sum.inr_injective h).symm) _
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun z _ => ev_extIf_of_mem hy (by simp) _

/-- **Off the discs of the interface pairs and of the nodal pairs `τ` does not change the map.** -/
theorem mapOf_tau_off {y : (NodedSurface.sigma Y).S} (hy : ∀ q, y ∉ 𝔅.disc (pairPt (B := B) q)) : mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) y = mapOf δ 𝔅 L hB x.2.2 y := by
  have hs : stdMap 𝔅 L (ZSp.par (tauV hβ 𝔅 L hB x)) y = stdMap 𝔅 L (ZSp.par x.2.2) y := by
    refine finsum_congr fun a => ?_
    rcases a with z | z | z
    · have h1 : y ∉ (𝔅.chart (PEnd.pt (.inl z : PEnd B))).symm '' closedBall 0 1 := hy (.inl z, false)
      exact (endPart_eq_zero h1).trans (endPart_eq_zero h1).symm
    · have h1 : y ∉ (𝔅.chart (PEnd.pt (.inr (.inl z) : PEnd B))).symm '' closedBall 0 1 := hy (.inl z, true)
      exact (endPart_eq_zero h1).trans (endPart_eq_zero h1).symm
    · rfl
  rw [mapOf_tau, mapOf_eq, hs, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero, add_zero]
  · exact fun e _ => (extNd_spec _).2.2.2 y (hy (.inr e, false)) (hy (.inr e, true))
  · exact fun z _ => (extIf_spec _).2 y (hy (.inl z, false)) (hy (.inl z, true))

include hB in
/-- The standard map at the upper end of an interface pair. -/
lemma stdMap_upper (m : NPar B) (z : IfacePair B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : stdMap 𝔅 L m ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) =
    β₀ p.1 • stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (-perOf B z.1.1) (-(covOf B z.1.1 : ℤ)) (m.1 z).2.1 ((m.1 z).2.2.1 + covOf B z.1.1 * (m.1 z).2.2.2) p := by
  have eo := hB.orbit_iface _ _ z.2
  have eT : perOf B z.1.2 = perOf B z.1.1 := by rw [perOf, perOf, eo]
  have ek : covOf B z.1.2 = covOf B z.1.1 := by rw [covOf, covOf, eo]
  have eγ : L.γ z.1.2 = L.γ z.1.1 := (L.iface _ _ z.2).symm
  rw [← stdVal_neg]
  refine (stdMap_polar hB m (.inr (.inl z)) hp).trans ?_
  change β₀ p.1 • stdVal (-1) (perOf B z.1.2) (covOf B z.1.2) (L.emb ∘ L.γ z.1.2) (m.1 z).2.1 ((m.1 z).2.2.1 + covOf B z.1.1 * (m.1 z).2.2.2) p = _
  rw [eT, ek, eγ]

include hB in
/-- The standard map at the lower end of an interface pair. -/
lemma stdMap_lower (m : NPar B) (z : IfacePair B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : stdMap 𝔅 L m ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) =
    β₀ p.1 • stdEnd (loopR (L.emb ∘ L.γ z.1.1)) (perOf B z.1.1) (covOf B z.1.1) (m.1 z).1 (m.1 z).2.2.1 p := by
  rw [← stdVal_pos]; exact stdMap_polar hB m (.inl z) hp

variable (hx : x ∈ tauDom hβ 𝔅 L hB)
include hx

/-- `R/2 > 3` at the glued interface pairs. -/
lemma three_lt_iface (z : IfacePair B) (hr : x.1 (ifaceIdx hB z) ≠ 0) : 3 < glLength (parGl (ifaceOrb δ L hB z).T (x.1 (ifaceIdx hB z), ifPar hB z x.2.2)) / 2 :=
  three_lt_half (coreGl_adapted (ifaceOrb δ L hB z).T_pos ((hx.2 _).lt_of_ne' hr) (mem_corePar hx z)).1 (mem_corePar hx z).2

/-- **For `s ≤ R/2 - 1` the new element is the old one**, at an interface pair. -/
theorem ifOut_low (z : IfacePair B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : x.1 (ifaceIdx hB z) ≠ 0 →
      p.1 ≤ glLength (parGl (ifaceOrb δ L hB z).T (x.1 (ifaceIdx hB z), ifPar hB z x.2.2)) / 2 - 1) :
    ifX (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifOut hβ 𝔅 L hB z x).1 (ifOut hβ 𝔅 L hB z x).2 p =
      ifX (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2) p ∧
    ifY (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifOut hβ 𝔅 L hB z x).1 (ifOut hβ 𝔅 L hB z x).2 p =
      ifY (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2) p := by
  by_cases hr : x.1 (ifaceIdx hB z) = 0
  · rw [ifOut_zero hr]; exact ⟨rfl, rfl⟩
  · have h0 := (hx.2 (ifaceIdx hB z)).lt_of_ne' hr
    have h1 := hp' hr
    refine ⟨(ifX_ifCo _ hβ (ifRad_good L hB z) h0 (mem_corePar hx z) _ hp (by linarith)).trans (ifNeck_low hβ _ _ _ h1), ?_⟩
    have h2 := (ifY_ifCo (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) h0 (mem_corePar hx z) (ifaceH 𝔅 L hB z x.2.2) hp (by linarith)).trans (ifNeck_up hβ _ _ _ h1)
    exact tShift_injective _ h2

omit hx in
lemma step_eq {F : Type} [AddCommGroup F] [Module ℝ F] {s : ℝ} {a b : F} (h : s ≤ 1 → a = b) : b + β₀ s • (a - b) = a := by
  rcases le_total s 1 with h1 | h1
  · rw [h h1, sub_self, smul_zero, add_zero]
  · rw [Real.smoothTransition.one_of_one_le h1, one_smul, add_sub_cancel]

/-- **The new map at the lower end of an interface pair.** -/
theorem mapOf_tau_lower (z : IfacePair B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) =
    ifX (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifOut hβ 𝔅 L hB z x).1 (ifOut hβ 𝔅 L hB z x).2 p := by
  rw [mapOf_tau_iface (z := z) (b := false) (y := (NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) (polar_mem_disc _ hp), ((extIf_spec _).1 p hp).1, stdMap_lower (hB := hB) _ z hp, stdMap_lower (hB := hB) _ z hp,
    mapOf_lower 𝔅 L z _ hp, valP_sub_sc, ← smul_sub, add_assoc, ← smul_add]
  refine Eq.trans ?_ (step_eq (s := p.1) fun h1 => (ifOut_low hx z hp fun hr => by linarith [three_lt_iface hx z hr]).1)
  refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
  rw [ifX, ifX]
  exact (add_comm _ _).trans (add_sub_add_comm _ _ _ _).symm

/-- **The new map at the upper end of an interface pair.** -/
theorem mapOf_tau_upper (z : IfacePair B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) =
    ifY (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifOut hβ 𝔅 L hB z x).1 (ifOut hβ 𝔅 L hB z x).2 p := by
  rw [mapOf_tau_iface (z := z) (b := true) (y := (NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) (polar_mem_disc _ hp), ((extIf_spec _).1 p hp).2, stdMap_upper (hB := hB) _ z hp, stdMap_upper (hB := hB) _ z hp,
    mapOf_upper 𝔅 L z _ hp, valN_sub_sc, ← smul_sub, add_assoc, ← smul_add]
  refine Eq.trans ?_ (step_eq (s := p.1) fun h1 => (ifOut_low hx z hp fun hr => by linarith [three_lt_iface hx z hr]).2)
  refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
  rw [ifY, ifY]
  exact (add_comm _ _).trans (add_sub_add_comm _ _ _ _).symm

lemma three_lt_node (e : FloorNode B) (ha : x.2.1 e ≠ 0) : 3 < glLength (x.2.1 e) / 2 := three_lt_half ha (hx.1.2.1 e)

/-- **For `s ≤ R/2 - 1` the new element is the old one**, at a nodal pair. -/
theorem ndOut_low (e : FloorNode B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : x.2.1 e ≠ 0 → p.1 ≤ glLength (x.2.1 e) / 2 - 1) :
    nodeX (ndOut hβ 𝔅 L hB e x).1 (ndOut hβ 𝔅 L hB e x).2 p = nodeX (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 p ∧
    nodeY (ndOut hβ 𝔅 L hB e x).1 (ndOut hβ 𝔅 L hB e x).2 p = nodeY (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 p := by
  by_cases ha : x.2.1 e = 0
  · rw [ndOut, ha, nodeCo_zero]; exact ⟨rfl, rfl⟩
  · have h1 := hp' ha
    exact ⟨(nodeX_nodeCo hβ ha (hx.1.2.1 e) _ _ hp (by linarith)).trans (nodeZ_low hβ _ _ h1),
      (nodeY_nodeCo hβ ha (hx.1.2.1 e) _ _ hp (by linarith)).trans (nodeZ_up hβ _ _ h1)⟩

/-- **The new map at the first point of a nodal pair.** -/
theorem mapOf_tau_nodeL (e : FloorNode B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) =
    nodeX (ndOut hβ 𝔅 L hB e x).1 (ndOut hβ 𝔅 L hB e x).2 p := by
  rw [mapOf_tau_node (e := e) (b := false) (y := (NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) (polar_mem_disc _ hp), ((extNd_spec _).1 p hp).1, mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) _ hp]
  refine Eq.trans ?_ (step_eq (s := p.1) fun h1 => (ndOut_low hx e hp fun hr => by linarith [three_lt_node hx e hr]).1)
  refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
  rw [nodeX, nodeX, nodeX, Prod.snd_sub, Prod.fst_sub, valP_sub_sc]
  exact (add_sub_add_comm _ _ _ _).symm

/-- **The new map at the second point of a nodal pair.** -/
theorem mapOf_tau_nodeR (e : FloorNode B) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) =
    nodeY (ndOut hβ 𝔅 L hB e x).1 (ndOut hβ 𝔅 L hB e x).2 p := by
  rw [mapOf_tau_node (e := e) (b := true) (y := (NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) (polar_mem_disc _ hp), ((extNd_spec _).1 p hp).2, mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) _ hp]
  refine Eq.trans ?_ (step_eq (s := p.1) fun h1 => (ndOut_low hx e hp fun hr => by linarith [three_lt_node hx e hr]).2)
  refine congrArg₂ (· + ·) rfl (congrArg _ ?_)
  rw [nodeY, nodeY, nodeY, Prod.snd_sub, Prod.fst_sub, valN_sub_sc]
  exact (add_sub_add_comm _ _ _ _).symm

omit hx in
/-- **The new value at a node.** -/
theorem mapOf_tau_center (e : FloorNode B) : mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) (nodeL e) = (ndOut hβ 𝔅 L hB e x).1 := by
  rw [mapOf_tau_node (e := e) (b := false) (y := nodeL e) (𝔅.mem_disc (pairPt_mem (.inr e, false))), (extNd_spec _).2.1, Prod.fst_sub]
  exact add_sub_cancel _ _

/-! ### `τ` is a retraction -/

omit hx in
lemma ifPar_tau (z : IfacePair B) : ifPar hB z (tauV hβ 𝔅 L hB x) = (ifOut hβ 𝔅 L hB z x).1 := rfl

theorem ifaceH_tau (z : IfacePair B) : ifaceH 𝔅 L hB z (tauV hβ 𝔅 L hB x) = (ifOut hβ 𝔅 L hB z x).2 := by
  refine val_ext (funext fun y => ?_) (funext fun y => ?_)
  · obtain ⟨p, hp, rfl, -⟩ := exists_upP y
    have h1 := (mapOf_lower 𝔅 L z (tauV hβ 𝔅 L hB x) hp).symm.trans (mapOf_tau_lower hx z hp)
    exact add_left_cancel h1
  · obtain ⟨p, hp, rfl, -⟩ := exists_dnP y
    have h1 := (mapOf_upper 𝔅 L z (tauV hβ 𝔅 L hB x) hp).symm.trans (mapOf_tau_upper hx z hp)
    exact add_left_cancel h1

theorem ndIn_tau (e : FloorNode B) : ndIn 𝔅 L hB e (tau hβ 𝔅 L hB x) = ndOut hβ 𝔅 L hB e x := by
  have hc := mapOf_tau_center (hβ := hβ) (𝔅 := 𝔅) (L := L) (hB := hB) (x := x) e
  refine Prod.ext hc (val_ext (funext fun y => ?_) (funext fun y => ?_))
  · obtain ⟨p, hp, rfl, -⟩ := exists_upP y
    have h1 := (mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) (tauV hβ 𝔅 L hB x) hp).symm.trans (mapOf_tau_nodeL hx e hp)
    rw [hc] at h1
    exact add_left_cancel h1
  · obtain ⟨p, hp, rfl, -⟩ := exists_dnP y
    have h1 := (mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) (tauV hβ 𝔅 L hB x) hp).symm.trans (mapOf_tau_nodeR hx e hp)
    rw [hc] at h1
    exact add_left_cancel h1

omit hx in
lemma ifIn_tau_eq (z : IfacePair B) : coreO (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) (ifIn 𝔅 L hB z x) =
    ((x.1 (ifaceIdx hB z), (ifOut hβ 𝔅 L hB z x).1), (ifOut hβ 𝔅 L hB z x).2) := rfl

lemma ifIn_tau (z : IfacePair B) : ifIn 𝔅 L hB z (tau hβ 𝔅 L hB x) = coreO (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) (ifIn 𝔅 L hB z x) := by
  rw [ifIn_tau_eq]
  exact Prod.ext rfl (ifaceH_tau hx z)

lemma ifOut_tau (z : IfacePair B) : ifOut hβ 𝔅 L hB z (tau hβ 𝔅 L hB x) = ifOut hβ 𝔅 L hB z x := by
  have h1 := ((isScSmooth_coreMap_retraction hβ (contDiff_orbitLoop (mem_ifaceOrb δ L hB z)) (ifRad_good L hB z) (ifaceOrb δ L hB z).k (ifaceOrb δ L hB z).δ_pos
    (ifaceOrb δ L hB z).T_pos).2 _ (hx.1.2.2 z) (hx.2 _)).2
  have h2 : coreO (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) (ifIn 𝔅 L hB z (tau hβ 𝔅 L hB x)) =
      coreO (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) (ifIn 𝔅 L hB z x) := by rw [ifIn_tau hx]; exact h1
  exact Prod.ext (congrArg (fun q => q.1.2) h2) (congrArg (fun q => q.2) h2)

lemma ndOut_tau (e : FloorNode B) : ndOut hβ 𝔅 L hB e (tau hβ 𝔅 L hB x) = ndOut hβ 𝔅 L hB e x := by
  rw [ndOut, ndIn_tau hx]
  exact nodeCo_idem hβ (hx.1.2.1 e) _

lemma extIf_tau (z : IfacePair B) :
    extIf 𝔅 hB L z 0 ((ifOut hβ 𝔅 L hB z (tau hβ 𝔅 L hB x)).2 - ifaceH 𝔅 L hB z (tau hβ 𝔅 L hB x).2.2) = 0 := by
  have h1 : (ifOut hβ 𝔅 L hB z (tau hβ 𝔅 L hB x)).2 = ifaceH 𝔅 L hB z (tau hβ 𝔅 L hB x).2.2 :=
    (congrArg Prod.snd (ifOut_tau hx z)).trans (ifaceH_tau hx z).symm
  exact (congrArg (extIf 𝔅 hB L z 0) (sub_eq_zero.2 h1)).trans (map_zero _)

lemma extNd_tau (e : FloorNode B) : extNd N 𝔅 hB e 0 (ndOut hβ 𝔅 L hB e (tau hβ 𝔅 L hB x) - ndIn 𝔅 L hB e (tau hβ 𝔅 L hB x)) = 0 :=
  (congrArg (extNd N 𝔅 hB e 0) (sub_eq_zero.2 ((ndOut_tau hx e).trans (ndIn_tau hx e).symm))).trans (map_zero _)

lemma rest_tau_tau : ZSp.rest (tauV hβ 𝔅 L hB (tau hβ 𝔅 L hB x)) = ZSp.rest (tauV hβ 𝔅 L hB x) := by
  let _ := hB.fintypeFree
  refine (rest_tauV hβ 𝔅 L hB (tau hβ 𝔅 L hB x)).trans ?_
  refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (Finset.sum_eq_zero fun z _ => extIf_tau hx z)) (Finset.sum_eq_zero fun e _ => extNd_tau hx e)).trans ?_
  exact (add_zero _).trans (add_zero _)

lemma par_tau_tau : ZSp.par (tauV hβ 𝔅 L hB (tau hβ 𝔅 L hB x)) = ZSp.par (tauV hβ 𝔅 L hB x) := by
  refine (par_tauV hβ 𝔅 L hB (tau hβ 𝔅 L hB x)).trans (Eq.trans ?_ (par_tauV hβ 𝔅 L hB x).symm)
  refine Prod.ext (funext fun z => congrArg Prod.fst (ifOut_tau hx z)) ?_
  change (ZSp.par (tau hβ 𝔅 L hB x).2.2).2 = (ZSp.par x.2.2).2
  rw [tau_v, par_tauV]

/-- **`τ ∘ τ = τ`.** -/
theorem tau_tau : tau hβ 𝔅 L hB (tau hβ 𝔅 L hB x) = tau hβ 𝔅 L hB x :=
  Prod.ext (tau_r hβ 𝔅 L hB _) (Prod.ext (tau_a hβ 𝔅 L hB _) (((tau_v hβ 𝔅 L hB _).trans (ZSp.ext (par_tau_tau hx) (rest_tau_tau hx))).trans (tau_v hβ 𝔅 L hB x).symm))

/-- `τ` maps its domain to itself. -/
theorem tau_mem : tau hβ 𝔅 L hB x ∈ tauDom hβ 𝔅 L hB := by
  refine ⟨⟨⟨hx.1.1.1, hx.1.1.2.1, fun z => ?_⟩, hx.1.2.1, fun z => ?_⟩, hx.2⟩
  · have h1 : (x.1 (ifaceIdx hB z), (ifPar hB z x.2.2).2.1 - (ifPar hB z x.2.2).1) ∈ lengthOpen (perOf B z.1.1) := hx.1.1.2.2 z
    have h2 : (ifOut hβ 𝔅 L hB z x).1.2.1 - (ifOut hβ 𝔅 L hB z x).1.1 = (ifPar hB z x.2.2).2.1 - (ifPar hB z x.2.2).1 := ifCo_diff _ _ _ _ _ _
    change (x.1 (ifaceIdx hB z), (ifOut hβ 𝔅 L hB z x).1.2.1 - (ifOut hβ 𝔅 L hB z x).1.1) ∈ lengthOpen (perOf B z.1.1)
    rwa [h2]
  · rw [ifIn_tau hx]
    exact ((isScSmooth_coreMap_retraction hβ (contDiff_orbitLoop (mem_ifaceOrb δ L hB z)) (ifRad_good L hB z) (ifaceOrb δ L hB z).k (ifaceOrb δ L hB z).δ_pos
      (ifaceOrb δ L hB z).T_pos).2 _ (hx.1.2.2 z) (hx.2 _)).1

end Tau

/-! ## 3. Sc-smoothness -/

section Smooth

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

theorem isScSmooth_ifIn (z : IfacePair B) : IsScSmooth (E := GSp δ hB N) (F := coreSc N (ifaceOrb δ L hB z).δ (ifaceOrb δ L hB z).δ_pos.le (ifaceOrb δ L hB z).δ_mono)
    univ (ifIn 𝔅 L hB z) :=
  (isScSmooth_ifQ z).scPair (isScDomain_univ _) (IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (isScSmooth_ifaceH 𝔅 L hB z) isScSmooth_gV (mapsTo_univ _ _))

theorem isScSmooth_ndIn (e : FloorNode B) : IsScSmooth (E := GSp δ hB N) (F := nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) univ (ndIn 𝔅 L hB e) :=
  IsScSmooth.scPair (isScDomain_univ _) (IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (isScSmooth_mapOf 𝔅 L hB (nodeL_notMem e)) isScSmooth_gV (mapsTo_univ _ _))
    (IsScSmooth.comp (isScDomain_univ _) (isScDomain_univ _) (isScSmooth_nodeH 𝔅 L hB (node_mem e) (nodeL_notMem e)) isScSmooth_gV (mapsTo_univ _ _))

theorem isOpen_tauOpen : IsOpen (tauOpen hβ 𝔅 L hB) := by
  have h1 : Continuous fun x : (GSp δ hB N) 0 => x.2.1 := continuous_fst.comp continuous_snd
  refine (isOpen_glueOpen hB).inter (IsOpen.inter ?_ ?_)
  · have : {x : (GSp δ hB N) 0 | ∀ e, ‖x.2.1 e‖ < 1 / 4} = ⋂ e, {x | ‖x.2.1 e‖ < 1 / 4} := by ext; simp
    exact this.symm.subst (motive := IsOpen) (isOpen_iInter_of_finite fun e => isOpen_lt ((continuous_apply e).comp h1).norm continuous_const)
  · have : {x : (GSp δ hB N) 0 | ∀ z, ifIn 𝔅 L hB z x ∈ coreNhd N (ifaceOrb δ L hB z).δ (ifaceOrb δ L hB z).δ_pos.le (ifaceOrb δ L hB z).δ_mono
          hβ (contDiff_orbitLoop (mem_ifaceOrb δ L hB z)) (ifRad_good L hB z) (ifaceOrb δ L hB z).k (ifaceOrb δ L hB z).T} =
        ⋂ z, ifIn 𝔅 L hB z ⁻¹' coreNhd N (ifaceOrb δ L hB z).δ (ifaceOrb δ L hB z).δ_pos.le (ifaceOrb δ L hB z).δ_mono
          hβ (contDiff_orbitLoop (mem_ifaceOrb δ L hB z)) (ifRad_good L hB z) (ifaceOrb δ L hB z).k (ifaceOrb δ L hB z).T := by ext; simp
    exact this.symm.subst (motive := IsOpen) (isOpen_iInter_of_finite fun z =>
      (isOpen_coreNhd hβ _ _ _ (ifaceOrb δ L hB z).δ_pos _).preimage (continuous_of_isScSmooth (isScSmooth_ifIn 𝔅 L hB z)))

/-- **The domain of `τ` is relatively open in the partial quadrant `{r ≥ 0}`.** -/
theorem isRelOpen_tauDom : IsRelOpenInQuadrant (GSp δ hB N) {x | ∀ m, 0 ≤ x.1 m} (tauDom hβ 𝔅 L hB) :=
  ⟨(isRelOpen_glueDom hB).isPartialQuadrant, tauOpen hβ 𝔅 L hB, isOpen_tauOpen hβ 𝔅 L hB, rfl⟩

/-- **It contains `{r = 0, |a_e| < 1/4}`.** -/
theorem mem_tauDom_zero {a : FloorNode B → ℂ} (ha : ∀ e, ‖a e‖ < 1 / 4) (v : (ZSp δ hB N) 0) :
    (((0 : Fin B.top → ℝ), a, v) : (GSp δ hB N) 0) ∈ tauDom hβ 𝔅 L hB :=
  ⟨⟨(mem_glueDom_zero (fun e => (ha e).trans (by norm_num)) v).1, ha, fun z => zero_mem_coreNhd hβ _ (ifRad_good L hB z) _ (ifaceOrb δ L hB z).T_pos _ _⟩, fun _ => le_rfl⟩

/-- **`τ` is sc-smooth.** -/
theorem isScSmooth_tau : IsScSmooth (E := GSp δ hB N) (F := GSp δ hB N) (tauDom hβ 𝔅 L hB) (tau hβ 𝔅 L hB) := by
  classical
  let _ := hB.fintypeFree
  have hd := (isRelOpen_tauDom hβ 𝔅 L hB).isScDomain
  have hu := isScDomain_univ (GSp δ hB N)
  have h1 : ∀ z, IsScSmooth (E := GSp δ hB N) (F := coreSc N (ifaceOrb δ L hB z).δ (ifaceOrb δ L hB z).δ_pos.le (ifaceOrb δ L hB z).δ_mono) (tauDom hβ 𝔅 L hB)
      fun x => coreO (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) (ifIn 𝔅 L hB z x) := fun z =>
    IsScSmooth.comp hd (Orbit.isScDomain_of_isOpen (isOpen_coreNhd hβ _ _ _ (ifaceOrb δ L hB z).δ_pos _))
      (isScSmooth_coreMap_retraction hβ (contDiff_orbitLoop (mem_ifaceOrb δ L hB z)) (ifRad_good L hB z) (ifaceOrb δ L hB z).k (ifaceOrb δ L hB z).δ_pos
        (ifaceOrb δ L hB z).T_pos).1 (IsScSmooth.of_subset hd (subset_univ _) (isScSmooth_ifIn 𝔅 L hB z)) fun x hx => hx.1.2.2 z
  have h2 : ∀ z, IsScSmooth (E := GSp δ hB N) (F := ScBanach.const (ℝ × W4)) (tauDom hβ 𝔅 L hB) fun x => ((x.1 (ifaceIdx hB z), (ifOut hβ 𝔅 L hB z x).1) : ℝ × W4) :=
    fun z => IsScSmooth.comp hd (isScDomain_univ _) ((fstSc _ _).isScSmooth (isScDomain_univ _)) (h1 z) (mapsTo_univ _ _)
  have h3 : ∀ z, IsScSmooth (E := GSp δ hB N) (F := WeightedOrbit.sc (ifaceOrb δ L hB z)) (tauDom hβ 𝔅 L hB) fun x => (ifOut hβ 𝔅 L hB z x).2 :=
    fun z => IsScSmooth.comp hd (isScDomain_univ _) ((sndSc _ _).isScSmooth (isScDomain_univ _)) (h1 z) (mapsTo_univ _ _)
  have h4 : ∀ z, IsScSmooth (E := GSp δ hB N) (F := WeightedOrbit.sc (ifaceOrb δ L hB z)) (tauDom hβ 𝔅 L hB) fun x => ifaceH 𝔅 L hB z x.2.2 :=
    fun z => IsScSmooth.of_subset hd (subset_univ _) (IsScSmooth.comp hu (isScDomain_univ _) (isScSmooth_ifaceH 𝔅 L hB z) isScSmooth_gV (mapsTo_univ _ _))
  have h5 : ∀ e, IsScSmooth (E := GSp δ hB N) (F := nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) (tauDom hβ 𝔅 L hB) (ndIn 𝔅 L hB e) :=
    fun e => IsScSmooth.of_subset hd (subset_univ _) (isScSmooth_ndIn 𝔅 L hB e)
  have h6 : ∀ e, IsScSmooth (E := GSp δ hB N) (F := nvSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) (tauDom hβ 𝔅 L hB) (ndOut hβ 𝔅 L hB e) := fun e =>
    isScSmooth_nodeCo hβ (δ.wt_pos _) hd (IsScSmooth.of_subset hd (subset_univ _)
      (isScSmooth_smooth_comp isScSmooth_gA (g := fun a : FloorNode B → ℂ => a e) (contDiff_apply _ _ _))) (h5 e) fun x hx => hx.1.2.1 e
  have h7 : IsScSmooth (E := GSp δ hB N) (F := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) (tauDom hβ 𝔅 L hB) fun x => ZSp.rest (tauV hβ 𝔅 L hB x) := by
    have h8 : IsScSmooth (E := GSp δ hB N) (F := (endSystem δ hB).sp (ℝ × RN N) 3 (by norm_num)) (tauDom hβ 𝔅 L hB) fun x => ZSp.rest x.2.2 :=
      IsScSmooth.of_subset hd (subset_univ _) (IsScSmooth.comp hu (isScDomain_univ _) ((sndSc _ _).isScSmooth (isScDomain_univ (ZSp δ hB N))) isScSmooth_gV (mapsTo_univ _ _))
    exact (h8.add hd (IsScSmooth.finsetSum hd _ fun z _ => IsScSmooth.comp hd (isScDomain_univ _) ((extIf 𝔅 hB L z).isScSmooth (isScDomain_univ _))
      ((h3 z).sub hd (h4 z)) (mapsTo_univ _ _))).add hd (IsScSmooth.finsetSum hd _ fun e _ => IsScSmooth.comp hd (isScDomain_univ _)
        ((extNd N 𝔅 hB e).isScSmooth (isScDomain_univ _)) ((h6 e).sub hd (h5 e)) (mapsTo_univ _ _))
  have h9 : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const (NPar B)) (tauDom hβ 𝔅 L hB) fun x => ZSp.par (tauV hβ 𝔅 L hB x) := by
    have k1 : IsScSmooth (E := GSp δ hB N) (F := ScBanach.const (NPar B)) (tauDom hβ 𝔅 L hB) fun x => ((0, (ZSp.par x.2.2).2) : NPar B) := by
      have k0 : IsScSmooth (E := ZSp δ hB N) (F := ScBanach.const (NPar B)) univ fun v => ZSp.par v := (fstSc _ _).isScSmooth (isScDomain_univ _)
      exact IsScSmooth.of_subset hd (subset_univ _) (IsScSmooth.comp hu (isScDomain_univ _)
        (isScSmooth_smooth_comp k0 (g := fun m : NPar B => ((0, m.2) : NPar B)) (contDiff_const.prodMk contDiff_snd)) isScSmooth_gV (mapsTo_univ _ _))
    have k2 : ∀ z, IsScSmooth (E := GSp δ hB N) (F := ScBanach.const (NPar B)) (tauDom hβ 𝔅 L hB) fun x => ((Pi.single z (ifOut hβ 𝔅 L hB z x).1, 0) : NPar B) := fun z =>
      isScSmooth_contDiff_comp hd (h2 z) (g := fun q : ℝ × W4 => ((Pi.single z q.2, 0) : NPar B))
        (((ContinuousLinearMap.single ℝ (fun _ : IfacePair B => W4) z).contDiff.comp contDiff_snd).prodMk contDiff_const)
    refine IsScSmooth.congr hd (fun x _ => ?_) (k1.add hd (IsScSmooth.finsetSum hd Finset.univ fun z _ => k2 z))
    refine Prod.ext ?_ ?_
    · funext z
      rw [par_tauV, Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
      refine (Eq.trans ?_ ((Finset.sum_pi_single z (fun z => (ifOut hβ 𝔅 L hB z x).1) Finset.univ).trans (if_pos (Finset.mem_univ _))))
      exact zero_add _
    · rw [par_tauV, Prod.snd_add, Prod.snd_sum, Finset.sum_const_zero, add_zero]
  exact (IsScSmooth.of_subset hd (subset_univ _) isScSmooth_gR).scPair hd ((IsScSmooth.of_subset hd (subset_univ _) isScSmooth_gA).scPair hd (h9.scPair hd h7))

/-- **7.4 (ii): the coretraction as an sc-smooth retraction** on the partial quadrant `{r ≥ 0}`. -/
def tauRet : ScRetraction (GSp δ hB N) {x | ∀ m, 0 ≤ x.1 m} where
  U := tauDom hβ 𝔅 L hB
  toFun := tau hβ 𝔅 L hB
  relOpen := isRelOpen_tauDom hβ 𝔅 L hB
  mapsTo _ hx := tau_mem hx
  isScSmooth := isScSmooth_tau hβ 𝔅 L hB
  idem _ hx := tau_tau hx

end Smooth

/-! ## 4. The gluing parameters at the pairs -/

section Par

variable {𝔅 : BuildingDisks B} {hB : B.IsBuilding 3 (δ.δ 0).δ}

/-- The gluing parameter `a_j` of a pair. -/
def pairGl (x : (GSp δ hB N) 0) : IfacePair B ⊕ FloorNode B → ℂ
  | .inl z => parGl (perOf B z.1.1) (x.1 (ifaceIdx hB z), ifPar hB z x.2.2)
  | .inr e => x.2.1 e

lemma pairGl_eq (x : (GSp δ hB N) 0) : ∀ j, pairGl x j = glPar x s(pairPt (j, false), pairPt (j, true))
  | .inl z => (glPar_iface x z).symm
  | .inr e => ((congrArg (glPar x) (node_mk e)).trans (glPar_node x e)).symm

/-- The two points of a pair form a nodal pair. -/
lemma pairPt_nodes : ∀ j : IfacePair B ⊕ FloorNode B, s(pairPt (j, false), pairPt (j, true)) ∈ (NodedSurface.sigma Y).nodes
  | .inl z => z.2.1
  | .inr e => node_mem e

include hB in
/-- **Every nodal point is a point of a pair.** -/
theorem exists_pair {u v : (NodedSurface.sigma Y).S} (h : s(u, v) ∈ (NodedSurface.sigma Y).nodes) :
    ∃ j b, pairPt (B := B) (j, b) = u ∧ pairPt (B := B) (j, !b) = v := by
  by_cases hu : u ∈ B.punct
  · have hu' : B.IsIface u v ∨ B.IsIface v u := by
      have h2 : ∀ {w}, s(u, w) ∈ (NodedSurface.sigma Y).nodes → w = v := fun {w} h' => by
        have := (NodedSurface.sigma Y).disjoint _ h _ h' u (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        exact (Sym2.congr_right.1 this).symm
      have nu : u ∈ (NodedSurface.sigma Y).nodalPts := ⟨_, h, Sym2.mem_mk_left _ _⟩
      rcases hu with (hu | ⟨w, hw⟩) | (hu | ⟨w, hw⟩)
      · exact absurd nu (Set.disjoint_left.1 hB.free_nodal (Or.inr hu))
      · exact Or.inl (h2 hw.1 ▸ hw)
      · exact absurd nu (Set.disjoint_left.1 hB.free_nodal (Or.inl (Or.inl hu)))
      · exact Or.inr (h2 (Sym2.eq_swap ▸ hw.1) ▸ hw)
    rcases hu' with h' | h'
    · exact ⟨.inl ⟨(u, v), h'⟩, false, rfl, rfl⟩
    · exact ⟨.inl ⟨(v, u), h'⟩, true, rfl, rfl⟩
  · have hv := (notMem_punct_of_node hB h hu).1
    let e : FloorNode B := ⟨s(u, v), h, fun y hy => by rcases Sym2.mem_iff.1 hy with rfl | rfl <;> assumption⟩
    have he : s(nodeL e, nodeR e) = s(u, v) := node_mk e
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨.inr e, false, h1, h2⟩
    · exact ⟨.inr e, true, h2, h1⟩

lemma glPar_pair (x : (GSp δ hB N) 0) (j : IfacePair B ⊕ FloorNode B) (b : Bool) : glPar x s(pairPt (j, b), pairPt (j, !b)) = pairGl x j := by
  cases b
  · exact (pairGl_eq x j).symm
  · exact (congrArg (glPar x) Sym2.eq_swap).trans (pairGl_eq x j).symm

include hB in
/-- The closed discs at the points of the pairs, on the pieces. -/
lemma disc_eq {c : I} (y : nodalPts (Y c)) : 𝔅.disc ⟨c, y.1⟩ = Sigma.mk c '' (𝔅.𝒟 c).cdisk y 1 := by
  have hf : (⟨c, y.1⟩ : (NodedSurface.sigma Y).S) ∉ B.neg ∪ B.pos := fun h =>
    Set.disjoint_left.1 hB.free_nodal (h.elim (fun h => Or.inl (Or.inl h)) Or.inr) (mem_nodalPts_sigma.2 y.2)
  change (𝔅.chart ⟨c, y.1⟩).symm '' closedBall 0 1 = _
  rw [chart_nodal' y hf, image_nodal]

/-- The closed discs of the glued pairs do not contain `q`. -/
def OffGlued (𝔅 : BuildingDisks B) (x : (GSp δ hB N) 0) (q : (NodedSurface.sigma Y).S) : Prop := ∀ j, pairGl x j ≠ 0 → ∀ b, q ∉ 𝔅.disc (pairPt (j, b))

lemma pairPt_nodes' (j : IfacePair B ⊕ FloorNode B) (b : Bool) : s(pairPt (B := B) (j, b), pairPt (j, !b)) ∈ (NodedSurface.sigma Y).nodes := by
  cases b
  · exact pairPt_nodes j
  · exact Sym2.eq_swap ▸ pairPt_nodes j

variable {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
include hx

/-- The points of a pair on the pieces, with the plumbing parameter. -/
theorem pair_piece (j : IfacePair B ⊕ FloorNode B) (b : Bool) : ∃ c, ∃ y : nodalPts (Y c), pairPt (B := B) (j, b) = ⟨c, y.1⟩ ∧
    pairPt (B := B) (j, !b) = ⟨c, (partner y).1⟩ ∧ (gluePar x c).at' y = gluingConst (pairGl x j) := by
  obtain ⟨c, y, h1, h2⟩ := mem_nodes_sigma.1 (pairPt_nodes' (B := B) j b)
  exact ⟨c, y, h1, h2, by rw [gluePar_at hx, ← h1, ← h2, glPar_pair]⟩

/-- These are the points of the core. -/
theorem offGlued_iff {q : (NodedSurface.sigma Y).S} : OffGlued 𝔅 x q ↔ q ∈ MultiDisks.core 𝔅.𝒟 (gluePar x) := by
  obtain ⟨c, q⟩ := q
  constructor
  · intro h y h0 hq
    obtain ⟨j, b, h1, h2⟩ := exists_pair (hB := hB) (mem_nodes_sigma.2 ⟨c, y, rfl, rfl⟩ : s((⟨c, y.1⟩ : (NodedSurface.sigma Y).S), ⟨c, (partner y).1⟩) ∈ _)
    refine h j (fun h3 => h0 ?_) b ?_
    · rw [gluePar_at hx, ← h1, ← h2, glPar_pair, h3, gluingConst_zero]
    · rw [h1, disc_eq (hB := hB)]; exact ⟨q, hq, rfl⟩
  · intro h j h0 b hq
    obtain ⟨c', y, h1, h2, ha⟩ := pair_piece hx j b
    rw [h1, disc_eq (hB := hB)] at hq
    obtain ⟨q', hq', h3⟩ := hq
    obtain ⟨rfl, h4⟩ := Sigma.mk.inj_iff.1 h3
    obtain rfl := eq_of_heq h4
    refine h y (fun h5 => h0 ?_) hq'
    rwa [ha, gluingConst_eq_zero_iff] at h5

/-- **The points of `S°`**: points off the discs of the glued pairs, or points of a neck. -/
theorem dom_cases {q : (NodedSurface.sigma Y).S} (hq : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) : OffGlued 𝔅 x q ∨
    ∃ j b, ∃ p : ℝ × ℝ, pairGl x j ≠ 0 ∧ 0 ≤ p.1 ∧ p.1 < glLength (pairGl x j) ∧ q = (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p := by
  by_cases h : OffGlued 𝔅 x q
  · exact Or.inl h
  right
  rw [OffGlued] at h
  push Not at h
  obtain ⟨j, h0, b, hd⟩ := h
  obtain ⟨c, y, h1, -, ha⟩ := pair_piece hx j b
  rw [h1, disc_eq (hB := hB)] at hd
  obtain ⟨q, hq', rfl⟩ := hd
  have hpi := Real.pi_pos
  have h2 := (SmallDiskStructure.mem_dom_iff hq').1 hq (by rw [ha]; exact fun h => h0 (gluingConst_eq_zero_iff.1 h))
  rw [ha, gluingConst_eq h0] at h2
  obtain ⟨p, hp, -⟩ := exists_expPolar_eq (norm_pos_iff.1 ((norm_nonneg _).trans_lt h2))
  have h3 := hq'.2
  rw [← hp, norm_expPolar'] at h3
  rw [← hp, norm_expPolar', norm_expPolar', Real.exp_lt_exp] at h2
  rw [Real.exp_le_one_iff] at h3
  refine ⟨j, b, p, h0, by nlinarith, by simp only at h2; nlinarith, ?_⟩
  rw [h1, polar_chart 𝔅 y p hB, hp]
  exact congrArg (Sigma.mk c) (((𝔅.𝒟 c).chart y).left_inv hq'.1).symm

/-- The points of the necks lie in `S°`. -/
theorem polar_mem_dom {j : IfacePair B ⊕ FloorNode B} {b : Bool} {p : ℝ × ℝ} (h0 : pairGl x j ≠ 0) (hp : 0 ≤ p.1) (hp' : p.1 < glLength (pairGl x j)) :
    (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x) := by
  obtain ⟨c, y, h1, -, ha⟩ := pair_piece hx j b
  rw [h1, polar_chart 𝔅 y p hB]
  have hz : ‖expPolar p‖ ≤ 1 := mem_closedBall_zero_iff.1 (expPolar_mem_ball hp)
  refine (SmallDiskStructure.mem_dom_iff (SmallDiskStructure.pt_mem_cdisk hz hz)).2 fun _ => ?_
  rw [SmallDiskStructure.chart_pt hz, ha, gluingConst_eq h0, norm_expPolar', norm_expPolar', Real.exp_lt_exp]
  have := Real.pi_pos
  simp only
  nlinarith

end Par

/-! ## 5. The glued map does not change, and determines the image -/

section Glue

variable {β : ℝ → ℝ} (hβ : IsCutoff β) {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ}
  {k : ∀ c, AlmostComplexStructure E2 (Y c).S} (hk : ∀ c, (𝔅.𝒟 c).AgreesOn (k c))

variable (β 𝔅 L) in
/-- The glued map as a function on `S°`. -/
def glueAt (x : (GSp δ hB N) 0) (q : (NodedSurface.sigma Y).S) : Tgt N := glueMap β 𝔅 L hk x (MultiDisks.proj 𝔅.𝒟 (gluePar x) hk q)

/-- The shift of the floor of the lower end. -/
def lowShift (x : (GSp δ hB N) 0) (z : IfacePair B) : ℝ := gluedShift x.1 (ifaceIdx hB z).castSucc

variable {x : (GSp δ hB N) 0} (hx : x ∈ glueDom hB)
include hx hβ

/-- Off the discs of the glued pairs the glued map is `s_i ∗ ũ_i`. -/
theorem glueAt_off {q : (NodedSurface.sigma Y).S} (h : OffGlued 𝔅 x q) (hq : q ∉ B.punct) :
    glueAt β 𝔅 L hk x q = tShift (gluedShift x.1 (flo hB q)) (mapOf δ 𝔅 L hB x.2.2 q) :=
  (glueMap_core 𝔅 L hk hβ x ((offGlued_iff hx).1 h)).trans (shiftedMap_apply 𝔅 L x hq)

/-- **The glued map on the neck of an interface pair.** -/
theorem glueAt_iface (z : IfacePair B) (h0 : x.1 (ifaceIdx hB z) ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 < glLength (pairGl x (.inl z))) :
    glueAt β 𝔅 L hk x ((NodedSurface.sigma Y).polar (𝔅.chart z.1.1) p) = tShift (lowShift x z)
      (ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2) p) ∧
    glueAt β 𝔅 L hk x ((NodedSurface.sigma Y).polar (𝔅.chart z.1.2) p) = tShift (lowShift x z)
      (ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2)
        (glLength (pairGl x (.inl z)) - p.1, glTwist (pairGl x (.inl z)) - p.2)) := by
  obtain ⟨⟨u, v⟩, hz⟩ := z
  obtain ⟨c, y, rfl, rfl⟩ := mem_nodes_sigma.1 hz.1
  have h1 := isIfaceRead_glueMap 𝔅 L hk hβ hx y hz
  constructor
  · have h2 := h1.low p hp fun _ => hp'
    rw [if_neg h0] at h2
    rw [polar_chart 𝔅 y p hB]
    exact h2
  · have h2 := h1.up p hp fun _ => hp'
    rw [if_neg h0] at h2
    rw [polar_chart 𝔅 (partner y) p hB]
    exact h2

/-- **The glued map on the neck of a nodal pair.** -/
theorem glueAt_node (e : FloorNode B) (h0 : x.2.1 e ≠ 0) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 < glLength (x.2.1 e)) :
    glueAt β 𝔅 L hk x ((NodedSurface.sigma Y).polar (𝔅.chart (nodeL e)) p) = tShift (gluedShift x.1 (flo hB (nodeL e)))
      (nodeZ β (x.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 p) ∧
    glueAt β 𝔅 L hk x ((NodedSurface.sigma Y).polar (𝔅.chart (nodeR e)) p) = tShift (gluedShift x.1 (flo hB (nodeL e)))
      (nodeZ β (x.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 (glLength (x.2.1 e) - p.1, glTwist (x.2.1 e) - p.2)) := by
  have key : ∀ {u v : (NodedSurface.sigma Y).S} (h : s(u, v) ∈ (NodedSurface.sigma Y).nodes) (hu : u ∉ B.punct) (a : ℂ) (_ : a = glPar x s(u, v)) (_ : a ≠ 0)
      (_ : p.1 < glLength a), glueAt β 𝔅 L hk x ((NodedSurface.sigma Y).polar (𝔅.chart u) p) = nodeZ β a (tShift (gluedShift x.1 (flo hB u)) (mapOf δ 𝔅 L hB x.2.2 u))
        (nodeH 𝔅 L hB h hu x.2.2) p ∧ glueAt β 𝔅 L hk x ((NodedSurface.sigma Y).polar (𝔅.chart v) p) =
          nodeZ β a (tShift (gluedShift x.1 (flo hB u)) (mapOf δ 𝔅 L hB x.2.2 u)) (nodeH 𝔅 L hB h hu x.2.2) (glLength a - p.1, glTwist a - p.2) := by
    intro u v h hu a ha h1 h2
    obtain ⟨c, y, rfl, rfl⟩ := mem_nodes_sigma.1 h
    obtain ⟨h3, h4⟩ := isNodeRead_glueMap 𝔅 L hk hβ hx y hu p hp fun _ => ha ▸ h2
    rw [nodeLow, if_neg (ha ▸ h1), ← ha] at h3
    rw [nodeUp, if_neg (ha ▸ h1), ← ha] at h4
    rw [polar_chart 𝔅 y p hB, polar_chart 𝔅 (partner y) p hB]
    exact ⟨h3, h4⟩
  have hs : ∀ (σ : ℝ) (b : Tgt N) (h : (orbitSc N (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0) p, nodeZ β (x.2.1 e) (tShift σ b) h p = tShift σ (nodeZ β (x.2.1 e) b h p) :=
    fun σ b h p => by
      rw [nodeZ_eq hβ, nodeZ_eq hβ]
      exact Prod.ext (by simp only [tShift, Prod.fst_add]; ring) rfl
  obtain ⟨h1, h2⟩ := key (node_mem e) (nodeL_notMem e) (x.2.1 e) (by rw [node_mk, glPar_node]) h0 hp'
  exact ⟨h1.trans (hs _ _ _ _), h2.trans (hs _ _ _ _)⟩

omit hx in
lemma glPar_tau (p : Sym2 (NodedSurface.sigma Y).S) : glPar (tau hβ 𝔅 L hB x) p = glPar x p := by
  by_cases h : ∃ z : IfacePair B, s(z.1.1, z.1.2) = p
  · obtain ⟨z, rfl⟩ := h
    rw [glPar_iface, glPar_iface]
    exact parGl_ifCo (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) _ _ _
  · by_cases h' : p ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ p, y ∉ B.punct
    · exact (glPar_node _ ⟨p, h'⟩).trans (glPar_node x ⟨p, h'⟩).symm
    · rw [glPar, dif_neg h, dif_neg h', glPar, dif_neg h, dif_neg h']

omit hx in
/-- **`τ` does not change the gluing parameters.** -/
theorem gluePar_tau : gluePar (tau hβ 𝔅 L hB x) = gluePar x := by
  funext c
  refine Subtype.ext (funext fun p => ?_)
  simp only [gluePar, glPar_tau]

omit hx in
lemma pairGl_tau (j : IfacePair B ⊕ FloorNode B) : pairGl (tau hβ 𝔅 L hB x) j = pairGl x j := by rw [pairGl_eq, pairGl_eq, glPar_tau]

omit hβ in
lemma pairGl_iface_ne {z : IfacePair B} : pairGl x (.inl z) ≠ 0 ↔ x.1 (ifaceIdx hB z) ≠ 0 := by
  rw [pairGl_eq]; exact (glPar_iface_eq_zero_iff hx z).not

omit hx

/-- **7.4 (i): `τ` changes the map only on the discs of the glued pairs, and there only for `s > R/2 - 1`.** -/
theorem mapOf_tau_low (hx : x ∈ tauDom hβ 𝔅 L hB) (j : IfacePair B ⊕ FloorNode B) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (hp' : pairGl x j ≠ 0 → p.1 ≤ glLength (pairGl x j) / 2 - 1) :
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) =
      mapOf δ 𝔅 L hB x.2.2 ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) := by
  have hx' := mem_glueDom_of_tauDom hx
  rcases j with z | e
  · have h1 := ifOut_low hx z hp fun h => hp' ((pairGl_iface_ne hx').2 h)
    cases b
    · exact (mapOf_tau_lower hx z hp).trans (h1.1.trans (mapOf_lower 𝔅 L z x.2.2 hp).symm)
    · exact (mapOf_tau_upper hx z hp).trans (h1.2.trans (mapOf_upper 𝔅 L z x.2.2 hp).symm)
  · have h1 := ndOut_low hx e hp hp'
    cases b
    · exact (mapOf_tau_nodeL hx e hp).trans (h1.1.trans (mapOf_nodeX 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 hp).symm)
    · exact (mapOf_tau_nodeR hx e hp).trans (h1.2.trans (mapOf_nodeY 𝔅 L (node_mem e) (nodeL_notMem e) x.2.2 hp).symm)

omit hβ in
/-- A point of a closed disc is the centre or has polar coordinates. -/
lemma disc_cases {j : (IfacePair B ⊕ FloorNode B) × Bool} {q : (NodedSurface.sigma Y).S} (hq : q ∈ 𝔅.disc (pairPt j)) :
    q = pairPt j ∨ ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ q = (NodedSurface.sigma Y).polar (𝔅.chart (pairPt j)) p := by
  obtain ⟨w, hw, rfl⟩ := hq
  by_cases h0 : w = 0
  · left
    have h1 := chart_hol (𝔅 := 𝔅) (pairPt j)
    rw [h0, ← h1.2.1, (𝔅.chart (pairPt j)).left_inv h1.1]
  · right
    obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
    have h2 := mem_closedBall_zero_iff.1 hw
    rw [norm_expPolar', Real.exp_le_one_iff] at h2
    exact ⟨p, by nlinarith [Real.pi_pos], rfl⟩

/-- **Off the discs of the glued pairs `τ` does not change the map.** -/
theorem mapOf_tau_offGlued (hx : x ∈ tauDom hβ 𝔅 L hB) {q : (NodedSurface.sigma Y).S} (h : OffGlued 𝔅 x q) (hq : q ∉ B.punct) :
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) q = mapOf δ 𝔅 L hB x.2.2 q := by
  by_cases h1 : ∀ j, q ∉ 𝔅.disc (pairPt (B := B) j)
  · exact mapOf_tau_off h1
  push Not at h1
  obtain ⟨⟨j, b⟩, hd⟩ := h1
  have h0 : pairGl x j = 0 := by_contra fun h0 => h j h0 b hd
  rcases disc_cases hd with rfl | ⟨p, hp, rfl⟩
  · rcases j with z | e
    · cases b
      · exact absurd (iface_punct z).1 hq
      · exact absurd (iface_punct z).2 hq
    · have h2 : ndOut hβ 𝔅 L hB e x = ndIn 𝔅 L hB e x := by
        rw [ndOut, show x.2.1 e = 0 from h0, nodeCo_zero]
      have h3 := (mapOf_tau_center (hβ := hβ) (𝔅 := 𝔅) (L := L) (hB := hB) (x := x) e).trans (congrArg Prod.fst h2)
      cases b
      · exact h3
      · exact (mapOf_node 𝔅 L (node_mem e) (nodeL_notMem e) _).trans (h3.trans (mapOf_node 𝔅 L (node_mem e) (nodeL_notMem e) _).symm)
  · exact mapOf_tau_low hβ hx j b hp fun h => absurd h0 h

/-- **7.4 (iii): the glued map does not change**, `⊕̄ ∘ τ = ⊕̄`. -/
theorem glueAt_tau (hx : x ∈ tauDom hβ 𝔅 L hB) {q : (NodedSurface.sigma Y).S} (hd : q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x)) (hq : q ∉ B.punct) :
    glueAt β 𝔅 L hk (tau hβ 𝔅 L hB x) q = glueAt β 𝔅 L hk x q := by
  have hx' := mem_glueDom_of_tauDom hx
  have hy := mem_glueDom_of_tauDom (tau_mem hx)
  rcases dom_cases (𝔅 := 𝔅) hx' hd with h | ⟨j, b, p, h0, hp, hp', rfl⟩
  · have h' : OffGlued 𝔅 (tau hβ 𝔅 L hB x) q := fun j hj => h j (by rwa [pairGl_tau] at hj)
    rw [glueAt_off hβ hk hx' h hq, glueAt_off hβ hk hy h' hq, tau_v, tau_r, mapOf_tau_offGlued hβ hx h hq]
  · rcases j with z | e
    · have hr := (pairGl_iface_ne hx').1 h0
      have hr' : 0 < x.1 (ifaceIdx hB z) := (hx.2 _).lt_of_ne' hr
      have hl := pairGl_tau hβ (𝔅 := 𝔅) (L := L) (x := x) (.inl z)
      have h1 := glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hx' z hr hp hp'
      have h2 := glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hy z hr hp (by rwa [hl])
      rw [hl, tau_v, ifaceH_tau hx, ifPar_tau] at h2
      have h3 : ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → p.1 ≤ glLength (pairGl x (.inl z)) →
          ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifOut hβ 𝔅 L hB z x).1 (ifOut hβ 𝔅 L hB z x).2 p =
          ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2) p := fun hp hp' =>
        ifNeck_ifCo (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) hr' (mem_corePar hx z) _ hp hp'
      cases b
      · exact h2.1.trans ((congrArg (tShift (lowShift x z)) (h3 hp hp'.le)).trans h1.1.symm)
      · exact h2.2.trans ((congrArg (tShift (lowShift x z)) (h3 (by simp only; linarith) (by simp only; linarith))).trans h1.2.symm)
    · have h1 := glueAt_node hβ hk (L := L) (𝔅 := 𝔅) hx' e h0 hp hp'
      have h2 := glueAt_node hβ hk (L := L) (𝔅 := 𝔅) hy e h0 hp hp'
      rw [ndIn_tau hx, tau_a, tau_r] at h2
      have h3 : ∀ {p : ℝ × ℝ}, 0 ≤ p.1 → p.1 ≤ glLength (x.2.1 e) → nodeZ β (x.2.1 e) (ndOut hβ 𝔅 L hB e x).1 (ndOut hβ 𝔅 L hB e x).2 p =
          nodeZ β (x.2.1 e) (ndIn 𝔅 L hB e x).1 (ndIn 𝔅 L hB e x).2 p := fun hp hp' => nodeZ_nodeCo hβ h0 (hx.1.2.1 e) _ _ hp hp'
      have hp2 : p.1 < glLength (x.2.1 e) := hp'
      cases b
      · exact h2.1.trans ((congrArg _ (h3 hp hp'.le)).trans h1.1.symm)
      · exact h2.2.trans ((congrArg _ (h3 (by simp only; linarith) (by simp only; linarith))).trans h1.2.symm)

omit hβ in
include hB in
/-- The points of the discs of the pairs with polar coordinates are not punctures. -/
lemma polar_pair_notMem (j : IfacePair B ⊕ FloorNode B) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) :
    (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p ∉ B.punct := by
  obtain ⟨c, y, h1, -⟩ := mem_nodes_sigma.1 (pairPt_nodes' (B := B) j b)
  rw [h1, polar_chart 𝔅 y p hB]
  exact pt_notMem_punct 𝔅 y hp hB

omit hβ in
/-- Equal nonzero gluing parameters have equal angles. -/
lemma angle_of_parGl {T r : ℝ} {P P' : W4} (h : parGl T (r, P') = parGl T (r, P)) (hP : 0 < orbitRho T r (P.2.1 - P.1)) (hP' : 0 < orbitRho T r (P'.2.1 - P'.1)) :
    ((P'.2.2.2 : ℝ) : S¹) = (P.2.2.2 : ℝ) := by
  have h1 : (orbitRho T r (P'.2.1 - P'.1) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * P'.2.2.2) =
    (orbitRho T r (P.2.1 - P.1) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * P.2.2.2) := h
  have hn : ∀ t : ℝ, ‖Complex.exp (-2 * Real.pi * Complex.I * t)‖ = 1 := fun t => by
    rw [show (-2 * Real.pi * Complex.I * t : ℂ) = ((-2 * Real.pi * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h2 := congrArg norm h1
  rw [norm_mul, norm_mul, hn, hn, mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hP'.le, Real.norm_of_nonneg hP.le] at h2
  rw [h2] at h1
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hP.ne') h1)
  refine circle_eq_iff.2 ⟨-n, ?_⟩
  have h3 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h4 : ((P'.2.2.2 : ℝ) : ℂ) = ((P.2.2.2 + (-n : ℤ) : ℝ) : ℂ) := by
    push_cast
    refine mul_left_cancel₀ h3 ?_
    linear_combination -hn
  exact_mod_cast h4

section Congr

variable {x' : (GSp δ hB N) 0} (ht : x ∈ tauDom hβ 𝔅 L hB) (ht' : x' ∈ tauDom hβ 𝔅 L hB) (hr : x'.1 = x.1) (ha : ∀ p, glPar x' p = glPar x p)
  (h : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → glueAt β 𝔅 L hk x' q = glueAt β 𝔅 L hk x q)
include ht ht' hr ha h

lemma ifOut_congr (z : IfacePair B) (h0 : pairGl x (.inl z) ≠ 0) : ∀ p : ℝ × ℝ, 0 ≤ p.1 →
    ifX (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifOut hβ 𝔅 L hB z x').1 (ifOut hβ 𝔅 L hB z x').2 p =
      ifX (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifOut hβ 𝔅 L hB z x).1 (ifOut hβ 𝔅 L hB z x).2 p ∧
    ifY (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifOut hβ 𝔅 L hB z x').1 (ifOut hβ 𝔅 L hB z x').2 p =
      ifY (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (ifOut hβ 𝔅 L hB z x).1 (ifOut hβ 𝔅 L hB z x).2 p := by
  have hd := mem_glueDom_of_tauDom ht
  have hd' := mem_glueDom_of_tauDom ht'
  have hr0 := (pairGl_iface_ne hd).1 h0
  have hr0' : x'.1 (ifaceIdx hB z) ≠ 0 := by rwa [hr]
  have hpos : 0 < x.1 (ifaceIdx hB z) := (ht.2 _).lt_of_ne' hr0
  have hj : pairGl x' (.inl z) = pairGl x (.inl z) := by rw [pairGl_eq, pairGl_eq, ha]
  have hR := ((by have h9 := three_lt_iface ht z hr0; exact (by linarith : 0 < glLength (parGl (ifaceOrb δ L hB z).T (x.1 (ifaceIdx hB z), ifPar hB z x.2.2)))) :
    0 < glLength (pairGl x (.inl z)))
  have hls : lowShift x' z = lowShift x z := by rw [lowShift, lowShift, hr]
  have key : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ glLength (pairGl x (.inl z)) →
      ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifPar hB z x.2.2) (ifaceH 𝔅 L hB z x.2.2) p =
        ifNeck β (ifaceOrb δ L hB z) (L.emb ∘ L.γ z.1.1) (x.1 (ifaceIdx hB z)) (ifPar hB z x'.2.2) (ifaceH 𝔅 L hB z x'.2.2) p := by
    intro p hp hp'
    rcases hp'.lt_or_eq with hlt | heq
    · have h1 := (glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hd z hr0 hp hlt).1
      have h2 := (glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hd' z hr0' hp (by rwa [hj])).1
      have h3 := h _ (polar_mem_dom (j := .inl z) (b := false) hd h0 hp hlt) (polar_pair_notMem (hB := hB) (.inl z) false hp)
      rw [hls, hr] at h2
      exact tShift_injective _ (h1.symm.trans (h3.symm.trans h2))
    · set p' : ℝ × ℝ := (0, glTwist (pairGl x (.inl z)) - p.2) with hp'd
      have h1 := (glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hd z hr0 (p := p') le_rfl hR).2
      have h2 := (glueAt_iface hβ hk (L := L) (𝔅 := 𝔅) hd' z hr0' (p := p') le_rfl (by rwa [hj])).2
      have h3 := h _ (polar_mem_dom (j := .inl z) (b := true) (p := p') hd h0 le_rfl hR) (polar_pair_notMem (hB := hB) (.inl z) true (p := p') le_rfl)
      rw [hls, hr, hj] at h2
      have hpp : ((glLength (pairGl x (.inl z)) - p'.1, glTwist (pairGl x (.inl z)) - p'.2) : ℝ × ℝ) = p :=
        Prod.ext (by simp only [hp'd]; linarith) (by simp only [hp'd]; ring)
      rw [hpp] at h1 h2
      exact tShift_injective _ (h1.symm.trans (h3.symm.trans h2))
  have hs : ((x.1 (ifaceIdx hB z), ifPar hB z x'.2.2), ifaceH 𝔅 L hB z x'.2.2) ∈ coreSmall N (ifaceOrb δ L hB z).δ (ifaceOrb δ L hB z).δ_pos.le (ifaceOrb δ L hB z).δ_mono
      (ifaceOrb δ L hB z).T (ifRad L hB z) := by have := (ht'.1.2.2 z).1; rwa [ifIn, hr] at this
  have h5 := (ifCo_congr (mem_ifaceOrb δ L hB z) hβ (ifRad_good L hB z) hpos (ht.1.2.2 z).1 hs
    (by have := hj; rwa [pairGl, pairGl, hr] at this) key).2
  intro p hp
  have h6 := h5 p hp
  rw [ifOut, hr]
  exact h6

lemma ndOut_congr (e : FloorNode B) (h0 : x.2.1 e ≠ 0) : ndOut hβ 𝔅 L hB e x' = ndOut hβ 𝔅 L hB e x := by
  have hd := mem_glueDom_of_tauDom ht
  have hd' := mem_glueDom_of_tauDom ht'
  have hj : x'.2.1 e = x.2.1 e := by
    have : pairGl x' (.inr e) = pairGl x (.inr e) := by rw [pairGl_eq, pairGl_eq, ha]
    exact this
  have hR := (by linarith [three_lt_node ht e h0] : 0 < glLength (x.2.1 e))
  rw [ndOut, ndOut, hj]
  refine (nodeCo_congr hβ h0 (ht.1.2.1 e) _ _ fun p hp hp' => ?_).symm
  rcases hp'.lt_or_eq with hlt | heq
  · have h1 := (glueAt_node hβ hk (L := L) (𝔅 := 𝔅) hd e h0 hp hlt).1
    have h2 := (glueAt_node hβ hk (L := L) (𝔅 := 𝔅) hd' e (by rwa [hj]) hp (by rwa [hj])).1
    have h3 := h _ (polar_mem_dom (j := .inr e) (b := false) hd h0 hp hlt) (polar_pair_notMem (hB := hB) (.inr e) false hp)
    rw [hj, hr] at h2
    exact tShift_injective _ (h1.symm.trans (h3.symm.trans h2))
  · set p' : ℝ × ℝ := (0, glTwist (x.2.1 e) - p.2) with hp'd
    have h1 := (glueAt_node hβ hk (L := L) (𝔅 := 𝔅) hd e h0 (p := p') le_rfl hR).2
    have h2 := (glueAt_node hβ hk (L := L) (𝔅 := 𝔅) hd' e (by rwa [hj]) (p := p') le_rfl (by rwa [hj])).2
    have h3 := h _ (polar_mem_dom (j := .inr e) (b := true) (p := p') hd h0 le_rfl hR) (polar_pair_notMem (hB := hB) (.inr e) true (p := p') le_rfl)
    rw [hj, hr] at h2
    have hpp : ((glLength (x.2.1 e) - p'.1, glTwist (x.2.1 e) - p'.2) : ℝ × ℝ) = p :=
      Prod.ext (by simp only [hp'd]; linarith) (by simp only [hp'd]; ring)
    rw [hpp] at h1 h2
    exact tShift_injective _ (h1.symm.trans (h3.symm.trans h2))

/-- The maps after `τ` agree off the punctures. -/
theorem mapOf_tau_congr {q : (NodedSurface.sigma Y).S} (hq : q ∉ B.punct) :
    mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x') q = mapOf δ 𝔅 L hB (tauV hβ 𝔅 L hB x) q := by
  have hd := mem_glueDom_of_tauDom ht
  have hd' := mem_glueDom_of_tauDom ht'
  have hj : ∀ j, pairGl x' j = pairGl x j := fun j => by rw [pairGl_eq, pairGl_eq, ha]
  by_cases h1 : OffGlued 𝔅 x q
  · have h1' : OffGlued 𝔅 x' q := fun j h0 => h1 j (by rwa [hj] at h0)
    have h2 := h q (MultiDisks.core_subset_dom ((offGlued_iff hd).1 h1)) hq
    rw [glueAt_off hβ hk hd h1 hq, glueAt_off hβ hk hd' h1' hq, hr] at h2
    rw [mapOf_tau_offGlued hβ ht h1 hq, mapOf_tau_offGlued hβ ht' h1' hq]
    exact tShift_injective _ h2
  rw [OffGlued] at h1
  push Not at h1
  obtain ⟨j, h0, b, hdj⟩ := h1
  rcases disc_cases hdj with rfl | ⟨p, hp, rfl⟩
  · rcases j with z | e
    · cases b
      · exact absurd (iface_punct z).1 hq
      · exact absurd (iface_punct z).2 hq
    · have h3 := (mapOf_tau_center (hβ := hβ) (𝔅 := 𝔅) (L := L) (hB := hB) (x := x') e).trans
        ((congrArg Prod.fst (ndOut_congr hβ hk ht ht' hr ha h e h0)).trans (mapOf_tau_center (hβ := hβ) (𝔅 := 𝔅) (L := L) (hB := hB) (x := x) e).symm)
      cases b
      · exact h3
      · exact (mapOf_node 𝔅 L (node_mem e) (nodeL_notMem e) _).trans (h3.trans (mapOf_node 𝔅 L (node_mem e) (nodeL_notMem e) _).symm)
  · rcases j with z | e
    · have h3 := ifOut_congr hβ hk ht ht' hr ha h z h0 p hp
      cases b
      · exact (mapOf_tau_lower ht' z hp).trans (h3.1.trans (mapOf_tau_lower ht z hp).symm)
      · exact (mapOf_tau_upper ht' z hp).trans (h3.2.trans (mapOf_tau_upper ht z hp).symm)
    · have h3 := ndOut_congr hβ hk ht ht' hr ha h e h0
      cases b
      · exact (mapOf_tau_nodeL ht' e hp).trans ((congrArg (fun q => nodeX q.1 q.2 p) h3).trans (mapOf_tau_nodeL ht e hp).symm)
      · exact (mapOf_tau_nodeR ht' e hp).trans ((congrArg (fun q => nodeY q.1 q.2 p) h3).trans (mapOf_tau_nodeR ht e hp).symm)

end Congr

/-- **7.4 (iii): on the image of `τ` the gluing map is injective.** If two points of the domain have the same `r`, the same gluing parameters, the same angles at the
interfaces with `r_m = 0`, and the same glued map, then `τ` takes the same value on them, up to integers added to the real representatives of the angles. -/
theorem tau_congr {x' : (GSp δ hB N) 0} (hx : x ∈ tauDom hβ 𝔅 L hB) (hx' : x' ∈ tauDom hβ 𝔅 L hB) (hr : x'.1 = x.1) (ha : ∀ p, glPar x' p = glPar x p)
    (hϑ : ∀ z : IfacePair B, x.1 (ifaceIdx hB z) = 0 → angleOf δ 𝔅 hB x'.2.2 z.1.1 z.1.2 = angleOf δ 𝔅 hB x.2.2 z.1.1 z.1.2)
    (h : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → glueAt β 𝔅 L hk x' q = glueAt β 𝔅 L hk x q) :
    ∃ l : Latt B, tauV hβ 𝔅 L hB x' = ZSp.mk (ZSp.par (tauV hβ 𝔅 L hB x) + l.vec) (ZSp.rest (tauV hβ 𝔅 L hB x)) := by
  refine (same_iff hB).1 ⟨fun q hq => mapOf_tau_congr hβ hk hx hx' hr ha h hq, fun z z' => ?_⟩
  by_cases hz : B.IsIface z z'
  · refine (angleOf_eq_iff hB ⟨(z, z'), hz⟩).2 ?_
    set w : IfacePair B := ⟨(z, z'), hz⟩
    have e1 : ∀ y : (GSp δ hB N) 0, ((ZSp.par (tauV hβ 𝔅 L hB y)).1 w).2.2.2 = ((ZSp.par y.2.2).1 w).2.2.2 := fun y => by
      rw [par_tauV]; rfl
    rw [e1, e1]
    by_cases h0 : x.1 (ifaceIdx hB w) = 0
    · exact (angleOf_eq_iff hB w).1 (hϑ w h0)
    · have h1 : pairGl x' (.inl w) = pairGl x (.inl w) := by rw [pairGl_eq, pairGl_eq, ha]
      rw [pairGl, pairGl, hr] at h1
      have hpos := (hx.2 (ifaceIdx hB w)).lt_of_ne' h0
      have h2 := (mem_corePar hx' w).1
      rw [hr] at h2
      exact angle_of_parGl h1 (orbitRho_pos hpos (mem_corePar hx w).1) (orbitRho_pos hpos h2)
  · have e1 : ∀ v : (ZSp δ hB N) 0, angleOf δ 𝔅 hB v z z' = ∅ := fun v => eq_empty_of_forall_notMem fun _ hw => hz hw.1
    rw [e1, e1]

/-- **The levels at the anchors do not change.** -/
theorem anchorLevel_tau {A : Anchors B} (hA : AnchorsOff 𝔅 A) : anchorLevel 𝔅 L hB A (tauV hβ 𝔅 L hB x) = anchorLevel 𝔅 L hB A x.2.2 := by
  funext i
  refine congrArg _ (Finset.sum_congr rfl fun p hp => congrArg Prod.fst (mapOf_tau_off fun j => ?_))
  obtain ⟨c, y, h1, -⟩ := mem_nodes_sigma.1 (pairPt_nodes' (B := B) j.1 j.2)
  rw [show pairPt j = ⟨c, y.1⟩ from h1, disc_eq (hB := hB)]
  exact hA i p hp c y

/-- **7.4 (iii) for points of the image**: two points `(r, a, ũ)`, `(r, a, ũ')` of the image of `τ` with the same gluing parameters, the same angles where `r_m = 0`, and the
same glued map are equal up to integers added to the real representatives of the angles. -/
theorem eq_of_glueAt_eq {x' : (GSp δ hB N) 0} (hx : x ∈ tauDom hβ 𝔅 L hB) (hx' : x' ∈ tauDom hβ 𝔅 L hB) (ht : tau hβ 𝔅 L hB x = x) (ht' : tau hβ 𝔅 L hB x' = x')
    (hr : x'.1 = x.1) (ha : ∀ p, glPar x' p = glPar x p)
    (hϑ : ∀ z : IfacePair B, x.1 (ifaceIdx hB z) = 0 → angleOf δ 𝔅 hB x'.2.2 z.1.1 z.1.2 = angleOf δ 𝔅 hB x.2.2 z.1.1 z.1.2)
    (h : ∀ q ∈ MultiDisks.dom 𝔅.𝒟 (gluePar x), q ∉ B.punct → glueAt β 𝔅 L hk x' q = glueAt β 𝔅 L hk x q) :
    ∃ l : Latt B, x'.2.2 = ZSp.mk (ZSp.par x.2.2 + l.vec) (ZSp.rest x.2.2) := by
  have h1 := tau_congr hβ hk hx hx' hr ha hϑ h
  rwa [show tauV hβ 𝔅 L hB x' = x'.2.2 from congrArg (fun y => y.2.2) ht', show tauV hβ 𝔅 L hB x = x.2.2 from congrArg (fun y => y.2.2) ht] at h1

/-- **On the domain of `τ` all gluing parameters satisfy `|a| < 1/4`.** -/
theorem norm_glPar_lt_quarter (hx : x ∈ tauDom hβ 𝔅 L hB) (p : Sym2 (NodedSurface.sigma Y).S) : ‖glPar x p‖ < 1 / 4 := by
  by_cases h : ∃ z : IfacePair B, s(z.1.1, z.1.2) = p
  · obtain ⟨z, rfl⟩ := h
    rw [glPar_iface]
    exact (mem_corePar hx z).2
  · by_cases h' : p ∈ (NodedSurface.sigma Y).nodes ∧ ∀ y ∈ p, y ∉ B.punct
    · rw [show glPar x p = x.2.1 ⟨p, h'⟩ from glPar_node x ⟨p, h'⟩]
      exact hx.1.2.1 _
    · rw [glPar, dif_neg h, dif_neg h', norm_zero]
      norm_num

end Glue

/-! ## 6. Small parameters and an example -/

section Small

variable {β : ℝ → ℝ} (hβ : IsCutoff β) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (hB : B.IsBuilding 3 (δ.δ 0).δ)

/-- **The domain of `τ` contains all small `r ≥ 0`**, for given `a` with `|a_e| < 1/4` and given `ũ`. -/
theorem exists_tauDom_of_small {a : FloorNode B → ℂ} (ha : ∀ e, ‖a e‖ < 1 / 4) (v : (ZSp δ hB N) 0) : ∃ ε > 0, ∀ r : Fin B.top → ℝ, (∀ m, 0 ≤ r m) →
    (∀ m, r m < ε) → ((r, a, v) : (GSp δ hB N) 0) ∈ tauDom hβ 𝔅 L hB := by
  have h1 : ∀ᶠ r : Fin B.top → ℝ in 𝓝 0, ((r, a, v) : (GSp δ hB N) 0) ∈ tauOpen hβ 𝔅 L hB :=
    (Continuous.prodMk_left (a, v) : Continuous fun r : Fin B.top → ℝ => (r, a, v)).continuousAt.eventually
      ((isOpen_tauOpen hβ 𝔅 L hB).mem_nhds (mem_tauDom_zero hβ 𝔅 L hB ha v).1)
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨ε, hε, fun r h0 hr => ⟨h2 ?_, h0⟩⟩
  rw [dist_zero_right, pi_norm_lt_iff hε]
  exact fun m => by rw [Real.norm_of_nonneg (h0 m)]; exact hr m

end Small

open Ellipsoid in
/-- **An example with one interface**: a building of height two over the ellipsoid `S³` with an interface pair, and a point of the image of `τ` with `0 < r`. -/
theorem exists_tau_ellipsoid {b : ℝ} (hb : 1 ≤ b) (hirr : Irrational b) :
    ∃ (δ : WeightSequence (ellCJ hb)) (I : Type) (_ : Finite I) (Y : I → NodalSurface 0) (B : BuildingData (ellSH hb) (NodedSurface.sigma Y))
      (hB : B.IsBuilding 3 (δ.δ 0).δ) (N : ℕ) (𝔅 : BuildingDisks B) (L : BaseLoops B N) (x : (GSp δ hB N) 0), B.top = 1 ∧ Nonempty (IfacePair B) ∧
        x ∈ tauDom Neck.isCutoff_stdCutoff 𝔅 L hB ∧ tau Neck.isCutoff_stdCutoff 𝔅 L hB x = x ∧ ∀ m, 0 < x.1 m := by
  obtain ⟨δ, I, hI, Y, B, hB, -, -, -, -, -, h1, h2, -⟩ := exists_mapSpace_ellipsoid hb hirr
  obtain ⟨N, 𝔅, L, -⟩ := exists_glueBuilding hB
  obtain ⟨v, -⟩ := exists_center 𝔅 L hB
  obtain ⟨ε, hε, h3⟩ := exists_tauDom_of_small Neck.isCutoff_stdCutoff 𝔅 L hB (a := 0) (fun e => by rw [Pi.zero_apply, norm_zero]; norm_num) v
  have h4 := h3 (fun _ => ε / 2) (fun _ => (half_pos hε).le) fun _ => half_lt_self hε
  exact ⟨δ, I, hI, Y, B, hB, N, 𝔅, L, _, h1, h2, tau_mem h4, tau_tau h4, fun _ => half_pos hε⟩

end SFT

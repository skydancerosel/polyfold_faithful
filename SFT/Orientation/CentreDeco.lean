import SFT.Orientation.CentreLaws
import SFT.Orientation.CentreZ
import SFT.Orientation.DecoSign
import SFT.Orientation.OrbitUnique

/-!
# The orientation `o (x, d)` as a function of the decoration

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11.1.

Let `x` be a smooth object whose building has one floor and no nodes, `d` and `d'` decorations at `x` which differ by the order of the punctures and by rotations of the markers by `j_x / κ_x`. The orientations `o (x, d)` and `o (x, d')` differ by the sign `decoSign`:
the Koszul sign for the parities of the orbits, times `(-1)^{j_x}` for the bad orbits.

* `CentreSetup.exists_change`: the comparison in one chart;
* `CentreNatural`: the statement that a morphism `φ : x → x'` carries the orientations `S.or` at `x` to the orientations `S'.or` at `x'`, if it carries the decorations to each other; **`centreNatural`**: it holds; `CentreSetup.or_eq`: the orientation depends only on the decoration;
* **`centreOrx_turn`**: the sign for `o (x, d)`, a consequence of `centreNatural`; **`centreOrx_renumber`**, **`centreOrx_rotate`**: the special cases of a change of the order and of a rotation of one marker;
* `centreOrx_act`: `φ_* o (x, d) = o (x', φ_* d)`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. In a chart -/

/-- **The parity of an orbit** in the trivializations of `𝔉`. -/
def _root_.SFT.Orientation.OrbitFrames.orbPar {d : WeightSelector J} {k : ℕ} (𝔉 : OrbitFrames d k) (P : orbits H) : ZMod 2 := orbitParity P.2 (𝔉.isFor P) (OrbitFrames.nondeg_orbit d P)

/-- Adapted coordinates for rays which differ by a rotation differ by the angle of the rotation. -/
theorem OrbitData.angle_of_rot {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {𝒪 𝒪' : OrbitData W J a u} {ray ray' : X.S → E2} (h : 𝒪.Marked ray) (h' : 𝒪'.Marked ray') (x : W.Γ) {θ r : ℝ} (hr : 0 < r) (e : ray' x = r • X.rot x θ (ray x)) :
    Angle (𝒪'.φ x) (𝒪.φ x) θ := by
  obtain ⟨s, hs, e1⟩ := h x
  obtain ⟨s', hs', e2⟩ := h' x
  have h1 := (𝒪'.end_ x).end_.hol.dφ_change (𝒪.end_ x).end_.hol (ray x)
  rw [e, map_smul, (𝒪'.end_ x).end_.hol.dφ_rot, h1, e1, Complex.real_smul] at e2
  refine ⟨s' / (r * s), div_pos hs' (mul_pos hr hs), ?_⟩
  have h2 : Complex.exp (2 * Real.pi * θ * Complex.I) * Complex.exp (-2 * Real.pi * (θ * Complex.I)) = 1 := by rw [← Complex.exp_add]; convert Complex.exp_zero using 2; ring
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  rw [Complex.ofReal_div, Complex.ofReal_mul, ← e2]
  generalize Complex.exp (2 * Real.pi * θ * Complex.I) = A at h2 ⊢
  generalize Complex.exp (-2 * Real.pi * (θ * Complex.I)) = B at h2 ⊢
  field_simp
  linear_combination (-(deriv (fun w => 𝒪'.φ x ((𝒪.φ x).symm w)) 0)) * h2

attribute [local instance] fintypeFreeX ChartData.decEnds ChartData.finEnds

namespace ChartData

variable {X : ChartData δ}

/-- The orbits of the data at the punctures are the orbits of the building. -/
theorem orbit_at [CompactSpace Q] (hl : ∀ m, (bld X.hB).IsLevel δ m) {k : ℕ} (𝔉 : OrbitFrames (δ.δ 0) k) (𝒪 : OrbitData (endSystem δ X.hB) J X.B.a X.B.u) (y : (endSystem δ X.hB).Γ) : X.B.orbit y.1 = some (𝒪.at_ y) := by
  choose γ hγ hγ' using fun P => 𝔉.isFor P
  obtain ⟨𝒪₀, h𝒪₀⟩ := Building.exists_hasTriv (β := bld X.hB) hl (γ := γ) (ψ := 𝔉.ψ) fun P => ⟨hγ P, hγ' P⟩
  obtain ⟨P, hP⟩ := X.hB.exists_orbit y.2
  have h1 : 𝒪.at_ y = OrbitData.at_ (W := endSystem δ X.hB) 𝒪₀ y := Subtype.ext (congrFun (OrbitData.P_eq (W := endSystem δ X.hB) 𝒪₀ 𝒪) y)
  rw [hP, h1]; exact congrArg some (Subtype.ext (h𝒪₀ y P hP).1.symm)

theorem isFree_of_mem (hT : X.B.top = 0) (y : (endSystem δ X.hB).Γ) : (bld X.hB).IsFree y.1 := (mem_punct_iff_of_top hT).1 y.2

variable [CompactSpace Q] (hT : X.B.top = 0) (hl : ∀ m, (bld X.hB).IsLevel δ m) {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {e e' : NumDeco bp (bld X.hB)} {𝒪 𝒪' : OrbitData (endSystem δ X.hB) J X.B.a X.B.u}

include hT hl in
/-- **Rotated markers and the angles between the coordinates.** -/
theorem angle_of_rayTurn {k : ℕ} (𝔉 : OrbitFrames (δ.δ 0) k) (hm : 𝒪.Marked e.ray) (hm' : 𝒪'.Marked e'.ray) {j : X.Srf.S → ℕ} (hj : RayTurn (bld X.hB) j e.ray e'.ray) (y : (endSystem δ X.hB).Γ) : Angle (𝒪'.φ y) (𝒪.φ y) (j y.1 * ((𝒪'.P y).k : ℝ)⁻¹) := by
  obtain ⟨r, hr, h1⟩ := hj y.1 (isFree_of_mem hT y) _ (X.orbit_at hl 𝔉 𝒪' y)
  exact OrbitData.angle_of_rot hm hm' y hr h1

theorem perm_of_order {l l' : List (endSystem δ X.hB).Γ} (hn : l.Nodup) (ha : ∀ x, x ∈ l) (hn' : l'.Nodup) (ha' : ∀ x, x ∈ l') : l.Perm l' := (List.perm_ext_iff_of_nodup hn hn').2 fun x => ⟨fun _ => ha' x, fun _ => ha x⟩

include hl in
open Classical in
/-- **The exponent of the sign in terms of the decorations.** -/
theorem exp_eq_decoSign {l l' : List (endSystem δ X.hB).Γ} (ho : IsEndOrder e.toDeco l) (hn : l.Nodup) (ha : ∀ x, x ∈ l) (ho' : IsEndOrder e'.toDeco l') (hn' : l'.Nodup) (ha' : ∀ x, x ∈ l') (j : X.Srf.S → ℕ) :
    (∑ x : (endSystem δ X.hB).Γ, (j x.1 : ZMod 2) * if IsBad H (𝒪'.P x) then 1 else 0) + Weyl.koszulExp (ptPr 𝒪 𝔉) l l' = decoSign 𝔉.orbPar (bld X.hB) j e.toDeco.ends e'.toDeco.ends := by
  have h1 : (∑ x : (endSystem δ X.hB).Γ, (j x.1 : ZMod 2) * if IsBad H (𝒪'.P x) then 1 else 0) = (l'.map fun x => (j x.1 : ZMod 2) * badPar (X.B.orbit x.1)).sum := by
    rw [← List.sum_toFinset _ hn', show l'.toFinset = Finset.univ from Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (ha' x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [X.orbit_at hl 𝔉 𝒪' x]; rfl
  have h2 : Weyl.koszulExp (ptPr 𝒪 𝔉) l l' = Weyl.koszulExp (fun x : (endSystem δ X.hB).Γ => Building.ptPar 𝔉.orbPar (bld X.hB) x.1) l l' := koszulExp_congr fun x _ => by
    change _ = opar 𝔉.orbPar (X.B.orbit x.1)
    rw [X.orbit_at hl 𝔉 𝒪 x]; rfl
  have hn2 : (l.map fun x => x.1).Nodup := hn.map Subtype.val_injective
  rw [decoSign, ← ho, ← ho', Weyl.koszulExp_map _ _ (perm_of_order hn ha hn' ha') hn2, List.map_map, h1, h2]
  rfl

end ChartData

/-! ## 2. The comparison in one chart -/

variable {𝒞 : ChartData δ → Prop} [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)} {x x' : a.S.A.Obj} {hx : x ∈ a.S.A.X.PObj.smoothSet} {hx' : x' ∈ a.S.A.X.PObj.smoothSet}
  (hd : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) (hsec : a.S.A.B.HasScPlusSectionsThrough)

/-- **Another decoration in the same chart.** -/
theorem CentreSetup.exists_change (hb : 𝔉.IsBased bp) (S : CentreSetup a 𝔉 bp hx) (e : NumDeco bp (bld S.T.i.X.hB)) :
    ∃ S' : CentreSetup a 𝔉 bp hx, S'.deco = (ModelDeco.inTriv S.T S.T.mem).symm (transport bp (S.T.pt x).2 e.cls) ∧
      ∀ j : S.T.i.X.Srf.S → ℕ, RayTurn (bld S.T.i.X.hB) j S.d.ray e.ray → OrSgn (q := orPt a.S.A.B x hx) (hf := hF.2) (decoSign 𝔉.orbPar (bld S.T.i.X.hB) j S.d.toDeco.ends e.toDeco.ends) (S.or hd hF hsec) (S'.or hd hF hsec) := by
  obtain ⟨𝒪, hU, hm⟩ := S.T.i.X.exists_centreEnds hb S.top_eq S.level e.toDeco
  obtain ⟨l, l1, l2, l3⟩ := exists_isEndOrder e.toDeco S.top_eq
  refine ⟨S.withEnds e hU hm l1 l2 l3, rfl, fun j hj => ?_⟩
  have h1 := S.or_withEnds e hU hm l1 l2 l3 hd hF hsec (perm_of_order S.nodup S.all l2 l3) (fun x => j x.1) (angle_of_rayTurn S.top_eq S.level 𝔉 S.marked hm hj)
  rw [exp_eq_decoSign S.level S.order S.nodup S.all l1 l2 l3 j] at h1
  exact h1

/-! ## 3. The orientation `o (x, d)` -/

variable (𝔉 bp) in
/-- **The morphisms carry the orientations to each other**: for `φ : x → x'` and choices `S` at `x`, `S'` at `x'` with `S'.deco = φ_* S.deco` one has `S'.or = φ_* S.or`. -/
def CentreNatural : Prop :=
  ∀ ⦃x x' : a.S.A.Obj⦄ (hx : x ∈ a.S.A.X.PObj.smoothSet) (hx' : x' ∈ a.S.A.X.PObj.smoothSet) (φ : a.S.A.Mor) (h1 : a.S.A.X.src φ = x) (h2 : a.S.A.X.tgt φ = x') (S : CentreSetup a 𝔉 bp hx) (S' : CentreSetup a 𝔉 bp hx'),
    S'.deco = ModelDeco.act bp φ h1 h2 S.deco → a.S.A.E.orMor hF hsec φ h1 h2 hx hx' (S.or hd hF hsec) = S'.or hd hF hsec

variable {hd hF hsec}

variable (𝔉 bp hd hF hsec) in
/-- **The morphisms carry the orientations to each other.** -/
theorem centreNatural : CentreNatural bp 𝔉 hd hF hsec := fun _ _ _ _ φ h1 h2 S S' e => S.orMor_or hd hF hsec φ h1 h2 S' e

/-- **The orientation at `x` depends only on the decoration.** -/
theorem CentreSetup.or_eq {S S' : CentreSetup a 𝔉 bp hx} (h : S'.deco = S.deco) : S'.or hd hF hsec = S.or hd hF hsec := by
  have h1 := centreNatural bp 𝔉 hd hF hsec hx hx (a.S.A.X.unit x) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) S S' (h.trans (ModelDeco.act_unit _).symm)
  rw [a.S.A.E.orMor_unit hF hsec rfl _ _ hx] at h1
  exact h1.symm

theorem CentreSetup.or_eq_centreOrx (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) (S : CentreSetup a 𝔉 bp hx) : S.or hd hF hsec = centreOrx hd hF hsec hx hn hb hp S.deco := by
  obtain ⟨S', h1, h2⟩ := isCentreOr_centreOrx hd hF hsec hx hn hb hp S.deco
  rw [← h2]; exact (CentreSetup.or_eq h1).symm

/-- **`φ_* o (x, d) = o (x', φ_* d)`.** -/
theorem centreOrx_act (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) (hp' : ((modelTriv a x').bld x').IsSmoothFloor) {φ : a.S.A.Mor} (h1 : a.S.A.X.src φ = x) (h2 : a.S.A.X.tgt φ = x') (d : ModelDeco a bp x) :
    a.S.A.E.orMor hF hsec φ h1 h2 hx hx' (centreOrx hd hF hsec hx hn hb hp d) = centreOrx hd hF hsec hx' hn hb hp' (ModelDeco.act bp φ h1 h2 d) := by
  obtain ⟨S, e1, e2⟩ := isCentreOr_centreOrx hd hF hsec hx hn hb hp d
  obtain ⟨S', e3, e4⟩ := isCentreOr_centreOrx hd hF hsec hx' hn hb hp' (ModelDeco.act bp φ h1 h2 d)
  rw [← e2, ← e4]
  exact centreNatural bp 𝔉 hd hF hsec hx hx' φ h1 h2 S S' (by rw [e3, e1])

/-- **A change of the decoration, read in a trivialization, is a change of the decoration in the chart.** -/
theorem CentreSetup.exists_turn (hb : 𝔉.IsBased bp) (S : CentreSetup a 𝔉 bp hx) {x₀ : a.S.A.Obj} (T : ChartTriv a x₀) (hy : x ∈ T.V) {d' : ModelDeco a bp x} {e e' : NumDeco bp (T.bld x)} (he : ModelDeco.inTriv T hy S.deco = e.cls) (he' : ModelDeco.inTriv T hy d' = e'.cls) :
    ∃ S' : CentreSetup a 𝔉 bp hx, S'.deco = d' ∧ ∀ j : (T.bld x).dom.S → ℕ, RayTurn (T.bld x) j e.ray e'.ray → OrSgn (q := orPt a.S.A.B x hx) (hf := hF.2) (decoSign 𝔉.orbPar (T.bld x) j e.toDeco.ends e'.toDeco.ends) (S.or hd hF hsec) (S'.or hd hF hsec) := by
  let F₁ : DecoMap bp (bld S.T.i.X.hB) (S.T.bld x) := decoMap bp (S.T.pt x).2
  let g : (S.T.bld x).Iso (T.bld x) := ChartTriv.morIso (T := S.T) (T' := T) (a.S.A.X.unit x) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) S.T.mem hy
  let F₂ : DecoMap bp (S.T.bld x) (T.bld x) := DecoMap.ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt g
  have key : ∀ c : DecoClass bp (S.T.bld x), ModelDeco.inTriv T hy ((ModelDeco.inTriv S.T S.T.mem).symm c) = F₂.map c := fun c => by
    have h1 := ModelDeco.inTriv_act (bp := bp) (a.S.A.X.src_unit x) (a.S.A.X.tgt_unit x) S.T T S.T.mem hy ((ModelDeco.inTriv S.T S.T.mem).symm c)
    rw [ModelDeco.act_unit, Equiv.apply_symm_apply] at h1
    exact h1
  obtain ⟨e₁, r1⟩ := F₁.exists_rel S.d
  have h1 : transport bp (S.T.pt x).2 S.d.cls = e₁.cls := F₁.map_mk_iff.2 r1
  have r2 : F₂.Rel e₁ e := F₂.map_mk_iff.1 (by rw [← h1, ← key]; exact he)
  obtain ⟨e₁', r2'⟩ := F₂.exists_rel' e'
  obtain ⟨e₀', r1'⟩ := F₁.exists_rel' e₁'
  obtain ⟨S', e1, e2⟩ := S.exists_change hd hF hsec hb e₀'
  refine ⟨S', ?_, fun j hj => ?_⟩
  · rw [e1]
    refine (ModelDeco.inTriv T hy).injective ((key _).trans (Eq.trans ?_ he'.symm))
    exact (congrArg F₂.map (F₁.map_mk_iff.2 r1')).trans (F₂.map_mk_iff.2 r2')
  · have h3 := RayTurn.pull (isRot_ofIso le_rfl (δ.δ 0).pos (δ.δ 0).lt g) r2 r2' hj
    have h4 := RayTurn.pull (isRot_decoMap (S.T.pt x).2) r1 r1' h3
    have h5 := e2 _ h4
    rw [← DecoMap.Rel.decoSign r1 r1' (fun y => j (F₂.f y)), ← DecoMap.Rel.decoSign r2 r2' j] at h5
    exact h5

/-- **The sign for a change of the decoration.** The decorations `d`, `d'` are read in a trivialization `T`; there they differ by the order and by rotations of the markers by `j_x / κ_x`. -/
theorem centreOrx_turn (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) {x₀ : a.S.A.Obj} (T : ChartTriv a x₀) (hy : x ∈ T.V) {d d' : ModelDeco a bp x} {e e' : NumDeco bp (T.bld x)}
    (he : ModelDeco.inTriv T hy d = e.cls) (he' : ModelDeco.inTriv T hy d' = e'.cls) {j : (T.bld x).dom.S → ℕ} (hj : RayTurn (T.bld x) j e.ray e'.ray) :
    OrSgn (q := orPt a.S.A.B x hx) (hf := hF.2) (decoSign 𝔉.orbPar (T.bld x) j e.toDeco.ends e'.toDeco.ends) (centreOrx hd hF hsec hx hn hb hp d) (centreOrx hd hF hsec hx hn hb hp d') := by
  obtain ⟨S, e1, e2⟩ := isCentreOr_centreOrx hd hF hsec hx hn hb hp d
  subst e1
  obtain ⟨S', rfl, e4⟩ := S.exists_turn (hd := hd) (hF := hF) (hsec := hsec) hb T hy he he'
  have h1 := e4 j hj
  rw [e2, CentreSetup.or_eq_centreOrx hn hb hp S'] at h1
  exact h1

/-- **Another order of the punctures**, with the same markers. -/
theorem centreOrx_renumber (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) {x₀ : a.S.A.Obj} (T : ChartTriv a x₀) (hy : x ∈ T.V) {d d' : ModelDeco a bp x} {e e' : NumDeco bp (T.bld x)}
    (he : ModelDeco.inTriv T hy d = e.cls) (he' : ModelDeco.inTriv T hy d' = e'.cls) (hr : e'.ray = e.ray) :
    OrSgn (q := orPt a.S.A.B x hx) (hf := hF.2) (Weyl.koszulExp (Building.ptPar 𝔉.orbPar (T.bld x)) e.toDeco.ends e'.toDeco.ends) (centreOrx hd hF hsec hx hn hb hp d) (centreOrx hd hF hsec hx hn hb hp d') := by
  have h1 := centreOrx_turn (hd := hd) (hF := hF) (hsec := hsec) (hx := hx) hn hb hp T hy he he' (j := fun _ => 0) (by rw [hr]; exact rayTurn_zero _ _)
  rw [decoSign_zero] at h1
  exact h1

open Classical in
/-- **The marker at the puncture `z` is rotated by `1 / κ`**, the order is the same: the orientation changes if and only if the orbit is bad. -/
theorem centreOrx_rotate (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : ((modelTriv a x).bld x).IsSmoothFloor) {x₀ : a.S.A.Obj} (T : ChartTriv a x₀) (hy : x ∈ T.V) {d d' : ModelDeco a bp x} {e e' : NumDeco bp (T.bld x)}
    (he : ModelDeco.inTriv T hy d = e.cls) (he' : ModelDeco.inTriv T hy d' = e'.cls) (hL : e'.toDeco.ends = e.toDeco.ends) (hen : e.toDeco.ends.Nodup) {z : (T.bld x).dom.S} (hz : z ∈ e.toDeco.ends) {P : orbits H} (hP : (T.bld x).data.orbit z = some P)
    (h0 : ∀ y, y ≠ z → e'.ray y = e.ray y) (h1 : e'.ray z = (T.bld x).dom.rot z (1 / P.1.k) (e.ray z)) :
    OrSgn (q := orPt a.S.A.B x hx) (hf := hF.2) (if IsBad H P.1 then 1 else 0) (centreOrx hd hF hsec hx hn hb hp d) (centreOrx hd hF hsec hx hn hb hp d') := by
  have hj : RayTurn (T.bld x) (fun y => if y = z then 1 else 0) e.ray e'.ray := fun y _ P' hP' => by
    refine ⟨1, one_pos, ?_⟩
    by_cases h : y = z
    · subst h
      obtain rfl : P = P' := Option.some.inj (hP.symm.trans hP')
      beta_reduce
      rw [if_pos rfl, one_smul, Nat.cast_one]; exact h1
    · beta_reduce
      rw [if_neg h, one_smul, Nat.cast_zero, zero_div, rot_zero]; exact h0 y h
  have h2 := centreOrx_turn (hd := hd) (hF := hF) (hsec := hsec) (hx := hx) hn hb hp T hy he he' hj
  rw [hL, decoSign_single hen hz, hP] at h2
  exact h2

end SFT

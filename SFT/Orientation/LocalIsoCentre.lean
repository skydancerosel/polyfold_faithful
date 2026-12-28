import SFT.Orientation.LocalIsoRead
import SFT.Orientation.LimitDeco
import SFT.Perturbation.RepresentativeData

/-!
# The orientation at a building with one floor, for two representatives of `∂̄_J`

Source: Fish–Hofer (arXiv:1808.07147), the bundle over the space of buildings and `∂̄_J` as a section of it; Hofer–Wysocki–Zehnder (Springer 2021), sc-Fredholm sections and their orientations, Chapter 12.

Let `R` and `R'` be two representatives of `∂̄_J`, and let `f, Φ` be a local isomorphism of their strong bundles near `x'` and `f(x')` which carries one section to the other. A trivialization of the bundle of `R` near `f(x')` gives one of the bundle
of `R'` near `x'` with the same chart of the space of buildings, so that a decoration at `f(x')` is a decoration at `x'`.

* `ChartTriv.mmorT_transport`, `ChartTriv.chart_transport_snd`: in these charts the maps of the tangent spaces and of the fibres are the identity.
* `ModelDeco.rep`, `ModelDeco.inTriv_rep`: the decoration at `x'`; in every trivialization it is the same decoration of the same building.
* `CentreSetup.exists_transport`: the choices for the orientation at `f(x')` are choices for the orientation at `x'`, and the local isomorphism carries one orientation to the other.
* **`orxViaAt_centreOrx`**: the local isomorphism carries the orientation `centreOrx` for `R` to the one for `R'`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT StrongBundle MPolyfold
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface EndSystem EndBundle ChartData Filler SecCoord SFT.Orientation Building Polyfold.SBLocalization

/-! ## 0. Chart points -/

section General

universe u
variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {W : Type u} [TopologicalSpace W] {P : W → X} [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})]

/-- A chart has its values in the domain of the retraction. -/
theorem chart_mem_U (c : StrongBundleChart PX P) {z : X} (hz : z ∈ c.φ.source) : c.φ z ∈ c.U := StrongRetr.mem_U_of_mem_O c.isRetraction (by rw [c.r_image]; exact c.φ.mapsTo_model z hz)

variable [T2Space W] [ParacompactSpace W] {B : StrongBundle PX P}

/-- An element of the fibre at a chart point is the coordinate of a vector over the point. -/
theorem exists_vector {x : X} (p : ChartPoint B x) (k : ↥p.K) : ∃ w, P w = x ∧ k.1 = (p.c w).2 := by
  have h1 := p.mem_K_of_mem k.2
  have h2 : (p.c.φ.model.E.toBase 1 p.z, k.1) ∈ p.c.toPartialEquiv.target := by rw [p.c.target_eq]; exact h1
  refine ⟨p.c.toPartialEquiv.symm (p.c.φ.model.E.toBase 1 p.z, k.1), ?_, ?_⟩
  · have h3 := p.c.toPartialEquiv.map_target h2
    have h4 := p.c.covers _ h3
    rw [p.c.toPartialEquiv.right_inv h2] at h4
    rw [p.c.source_eq] at h3
    exact p.c.φ.toPartialEquiv.injOn h3 p.mem_source (h4.symm.trans p.toBase_z)
  · exact (congrArg Prod.snd (p.c.toPartialEquiv.right_inv h2)).symm

/-- The derivatives of one map at one point, on two relatively open sets. -/
theorem scDeriv_two {G F : ScBanach} {C : Set (G 0)} {W W' : Set (G 0)} (hW : IsRelOpenInQuadrant G C W) (hW' : IsRelOpenInQuadrant G C W') {g g' : G 0 → F 0} (hg : IsSc1 W g) (hg' : IsSc1 W' g') (e : g = g') {z z' : G 1}
    (hz : G.toBase 1 z ∈ W) (hz' : G.toBase 1 z' ∈ W') (ez : G.toBase 1 z = G.toBase 1 z') : scDeriv W g z = scDeriv W' g' z' := by
  obtain rfl : z = z' := G.toBase_injective 1 ez
  subst e
  have hI : IsRelOpenInQuadrant G C (W ∩ W') := by
    obtain ⟨h1, O, h2, h3⟩ := hW
    obtain ⟨-, O', h2', h3'⟩ := hW'
    exact ⟨h1, O ∩ O', h2.inter h2', by rw [h3, h3']; ext; simp only [mem_inter_iff]; tauto⟩
  exact scDeriv_eq_of_eqOn_relOpen hI hg hg' inter_subset_left inter_subset_right (fun _ _ => rfl) (z := z) ⟨hz, hz'⟩

section Tan

variable {x : X} {p : ChartPoint B x} {G F' : ScBanach} {C : Set (G 0)} (M : ChartParam p G F' C)

theorem tan_eq_of {w : ↥p.T} {q : G 0} (h : (w : p.c.φ.model.E 0) = M.Dg q) : M.tan w = q := M.tan.eq_symm_apply.1 (Subtype.ext h)

theorem Dg_tan (v : ↥p.T) : M.Dg (M.tan v) = (v : p.c.φ.model.E 0) := congrArg Subtype.val (M.tan.symm_apply_apply v)

end Tan

end General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R R' : CRRep δ} {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {f : R'.S.A.Obj → R.S.A.Obj} {g : R.S.A.Obj → R'.S.A.Obj} {Φ : R'.S.A.W → R.S.A.W} {Ψ : R.S.A.W → R'.S.A.W} {U : Set R'.S.A.Obj} {U' : Set R.S.A.Obj}
  (h : R'.S.A.B.IsLocalIso₂ R.S.A.B f g Φ Ψ U U') (hΓ : ∀ w, R'.S.A.P w ∈ U → R.S.Γ (R.S.A.E.toEpGroupoid.π (Φ w)) = R'.S.Γ (R'.S.A.E.toEpGroupoid.π w))
  {x' : R'.S.A.Obj} {x : R.S.A.Obj} (hU : x' ∈ U) (hx : f x' = x)

/-! ## 1. The maps of the tangent spaces and of the fibres in one chart -/

namespace ChartTriv

variable (T : ChartTriv R x) {y' : R'.S.A.Obj} {y : R.S.A.Obj}

/-- In the chart of `T` and the chart carried along the local isomorphism, the map of the tangent spaces is the identity. -/
theorem mmorT_transport (hy : y ∈ T.V) (hy' : y' ∈ (T.transport h hΓ hU hx).V) (hs : y ∈ R.S.A.X.PObj.smoothSet) (hs' : y' ∈ R'.S.A.X.PObj.smoothSet) (hUy : y' ∈ U) (e : f y' = y)
    (c : ChartPoint R.S.A.B y) (hc : c.c.φ.source ⊆ U') (v : ↥(T.centrePt hy hs).T) :
    (show T.i.X.Sp 0 from ((h.toLocalIso.mmorT (T.centrePt hy hs) ((T.transport h hΓ hU hx).centrePt hy' hs') c hc hUy e v : ↥((T.transport h hΓ hU hx).centrePt hy' hs').T) : ((T.transport h hΓ hU hx).centrePt hy' hs').c.φ.model.E 0)) =
      (show T.i.X.Sp 0 from (v : (T.centrePt hy hs).c.φ.model.E 0)) := by
  let p' := T.centrePt hy hs
  have hyU : y ∈ U' := e ▸ h.base.mapsTo hUy
  have h1 := mmorT_eq_scDeriv h.toLocalIso (T.centrePt hy hs) ((T.transport h hΓ hU hx).centrePt hy' hs') c hc hUy e p'.c.relOpen (g := fun u => u) (isScSmooth_id p'.c.relOpen.isScDomain).isSc1 (by
    filter_upwards [p'.c.φ.isOpen_source.mem_nhds p'.mem_source, h.base.isOpen_target.mem_nhds hyU] with z hz hzU
    refine ⟨chart_mem_U p'.c hz, ?_⟩
    change (T.ψ (f (g z))).down.1 = (T.ψ z).down.1
    rw [h.base.right_inv z hzU]) v
  refine h1.trans ?_
  have hz : p'.z ∈ p'.c.φ.model.E.lvlSet p'.c.U 1 := p'.mem_U
  exact congrArg (fun L : p'.c.φ.model.E 0 →L[ℝ] p'.c.φ.model.E 0 => L v) ((ScOperator.id p'.c.φ.model.E).scDeriv_eq p'.c.relOpen.isScDomain hz)

/-- The second coordinates in the two charts. -/
theorem chart_transport_snd {w : R.S.A.W} (hw : R.S.A.P w ∈ U') : (show T.i.X.Fm 0 from ((T.transport h hΓ hU hx).chart (Ψ w)).2) = (show T.i.X.Fm 0 from (T.chart w).2) := by
  have h2 : Φ (Ψ w) = w := h.zero.right_inv w hw
  have h3 : (show T.i.X.Fm 0 from ((T.transport h hΓ hU hx).chart (Ψ w)).2) = (show T.i.X.Fm 0 from (T.chart (Φ (Ψ w))).2) := rfl
  rw [h3, h2]

end ChartTriv

/-! ## 2. The parametrizations -/

section Param

variable {T : ChartTriv R x} (hs : x ∈ R.S.A.X.PObj.smoothSet) (hs' : x' ∈ R'.S.A.X.PObj.smoothSet) {G F' : ScBanach} {C : Set (G 0)}
  (M' : ChartParam (T.centrePt T.mem hs) G F' C) (M : ChartParam ((T.transport h hΓ hU hx).centrePt (T.transport h hΓ hU hx).mem hs') G F' C)

/-- Two parametrizations by the same maps in the two charts, on the tangent spaces. -/
theorem tan_mmorT_transport (hg : (show G 0 → T.i.X.Sp 0 from M.g) = (show G 0 → T.i.X.Sp 0 from M'.g)) (hcen : G.toBase 1 M.cen = G.toBase 1 M'.cen) (c : ChartPoint R.S.A.B x) (hc : c.c.φ.source ⊆ U') (v : ↥(T.centrePt T.mem hs).T) :
    M.tan (h.toLocalIso.mmorT (T.centrePt T.mem hs) _ c hc hU hx v) = M'.tan v := by
  have h1 := T.mmorT_transport h hΓ hU hx T.mem (T.transport h hΓ hU hx).mem hs hs' hU hx c hc v
  have h2 : (show G 0 →L[ℝ] T.i.X.Sp 0 from M'.Dg) = (show G 0 →L[ℝ] T.i.X.Sp 0 from M.Dg) :=
    scDeriv_two (F := T.i.X.Sp) M'.relOpen M.relOpen M'.smooth_g.isSc1 M.smooth_g.isSc1 hg.symm M'.cen_mem M.cen_mem hcen.symm
  have h3 : (show T.i.X.Sp 0 from M'.Dg (M'.tan v)) = (show T.i.X.Sp 0 from (v : (T.centrePt T.mem hs).c.φ.model.E 0)) := Dg_tan M' v
  have h4 := congrArg (fun L : G 0 →L[ℝ] T.i.X.Sp 0 => L (M'.tan v)) h2
  have h5 := h1.trans (h3.symm.trans h4)
  refine tan_eq_of M ?_
  exact h5

theorem fibre_mmorK_transport (hA : (show G 0 → T.i.X.Fm 0 →L[ℝ] F' 0 from M.A) = (show G 0 → T.i.X.Fm 0 →L[ℝ] F' 0 from M'.A)) (hcen : G.toBase 1 M.cen = G.toBase 1 M'.cen) (c : ChartPoint R.S.A.B x) (hc : c.c.φ.source ⊆ U') (k : ↥(T.centrePt T.mem hs).K) :
    M.fibre (h.toLocalIso.mmorK (T.centrePt T.mem hs) _ c hc hU hx k) = M'.fibre k := by
  let q := T.centrePt T.mem hs
  have hv := exists_vector (B := R.S.A.B) q k
  obtain ⟨w, hw, hk⟩ := hv
  have h1 := mmorK_snd h.toLocalIso (T.centrePt T.mem hs) ((T.transport h hΓ hU hx).centrePt (T.transport h hΓ hU hx).mem hs') c hc hU hx hw k hk
  have h2 := T.chart_transport_snd h hΓ hU hx (w := w) (by rw [hw]; exact hx ▸ h.base.mapsTo hU)
  have h3 : ∀ {L L' : T.i.X.Fm 0 →L[ℝ] F' 0} {a b : T.i.X.Fm 0}, L = L' → a = b → L a = L' b := by rintro _ _ _ _ rfl rfl; rfl
  exact h3 ((congrFun hA _).trans (congrArg (show G 0 → T.i.X.Fm 0 →L[ℝ] F' 0 from M'.A) hcen)) (h1.trans (h2.trans hk.symm))

/-- The parametrization by sections along the map of the centre, in the chart which is carried along the local isomorphism. -/
theorem exists_centreParam_transport [IsEmpty (Fin T.i.X.B.top)] [IsEmpty (FloorNode T.i.X.B)] [IsEmpty (IfacePair T.i.X.B)] {𝒜 : Ambient J (emC T.i.X.L)} {h₀ : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}
    (hc : (T.pt x).1 = T.i.X.center) (C : SecCoord T.i.X 𝒜 h₀) (Fc : FibreChange C) :
    ∃ M : ChartParam ((T.transport h hΓ hU hx).centrePt (T.transport h hΓ hU hx).mem hs') (KSrc T.i.X 𝒜 h₀) ((mapBundle 𝒜 h₀).sp 2 le_rfl) (kquad T.i.X 𝒜 h₀),
      (show (KSrc T.i.X 𝒜 h₀) 0 → T.i.X.Sp 0 from M.g) = (fun p => C.fwd (inclK p)) ∧ (show (KSrc T.i.X 𝒜 h₀) 0 → T.i.X.Fm 0 →L[ℝ] _ from M.A) = (fun p => Fc.A (C.fwd (inclK p))) ∧ (KSrc T.i.X 𝒜 h₀).toBase 1 M.cen = kcen T.i.X 𝒜 h₀ ∧
        (show T.i.X.Sp 0 → (KSrc T.i.X 𝒜 h₀) 0 from M.inv) = (fun w => projK (C.inv w)) ∧ M.Bc = Fc.B T.i.X.center :=
  by
  have i1 : IsEmpty (FloorNode (T.transport h hΓ hU hx).i.X.B) := ‹IsEmpty (FloorNode T.i.X.B)›
  have i2 : IsEmpty (IfacePair (T.transport h hΓ hU hx).i.X.B) := ‹IsEmpty (IfacePair T.i.X.B)›
  have K := ChartTriv.exists_centreParam (T := T.transport h hΓ hU hx) (T.transport h hΓ hU hx).mem hs' (by subst hx; exact hc) C Fc
  dsimp only [ChartTriv.transport] at K ⊢
  exact K

end Param

/-! ## 3. The decorations -/

namespace ModelDeco

variable {y' : R'.S.A.Obj} {hU}

/-- **The isomorphism of a unit** in the trivializations carried along the local isomorphism is the one before. -/
theorem morIso_transport {x₁' : R'.S.A.Obj} {x₁ : R.S.A.Obj} (hU₁ : x₁' ∈ U) (hx₁ : f x₁' = x₁) (T : ChartTriv R x) (T₁ : ChartTriv R x₁) (hy : y' ∈ (T.transport h hΓ hU hx).V) (hy₁ : y' ∈ (T₁.transport h hΓ hU₁ hx₁).V) :
    (show (T.bld (f y')).Iso (T₁.bld (f y')) from ChartTriv.morIso (T := T.transport h hΓ hU hx) (T' := T₁.transport h hΓ hU₁ hx₁) (R'.S.A.X.unit y') (R'.S.A.X.src_unit y') (R'.S.A.X.tgt_unit y') hy hy₁) =
      ChartTriv.morIso (T := T) (T' := T₁) (R.S.A.X.unit (f y')) (R.S.A.X.src_unit _) (R.S.A.X.tgt_unit _) hy.2.1 hy₁.2.1 := by
  symm
  refine ChartTriv.IsMorIso.eq_morIso (T := T.transport h hΓ hU hx) (T' := T₁.transport h hΓ hU₁ hx₁) fun w e e1 e2 => ?_
  have hΦ : R.S.A.P (Φ w) = f y' := by rw [h.covers (by rw [e1]; exact hy.1), e1]
  have u1 : ∀ e : R'.S.A.P w = R'.S.A.X.src (R'.S.A.X.unit y'), R'.S.A.E.μ ⟨(R'.S.A.X.unit y', w), e⟩ = w := fun e => by
    refine (R'.S.A.E.μ_congr ?_).trans (R'.S.A.E.μ_unit w)
    change (R'.S.A.X.unit y', w) = (R'.S.A.X.unit (R'.S.A.P w), w)
    rw [e1]
  have u2 : ∀ e : R.S.A.P (Φ w) = R.S.A.X.src (R.S.A.X.unit (f y')), R.S.A.E.μ ⟨(R.S.A.X.unit (f y'), Φ w), e⟩ = Φ w := fun e => by
    refine (R.S.A.E.μ_congr ?_).trans (R.S.A.E.μ_unit (Φ w))
    change (R.S.A.X.unit (f y'), Φ w) = (R.S.A.X.unit (R.S.A.P (Φ w)), Φ w)
    rw [hΦ]
  have he : R.S.A.P (Φ w) = R.S.A.X.src (R.S.A.X.unit (f y')) := hΦ.trans (R.S.A.X.src_unit _).symm
  have k1 := ChartTriv.isMorIso_morIso (T := T) (T' := T₁) (h1 := R.S.A.X.src_unit (f y')) (h2 := R.S.A.X.tgt_unit (f y')) (hy := hy.2.1) (hy' := hy₁.2.1) (Φ w) he hΦ (by rw [u2]; exact hΦ)
  rw [T.transport_form h hΓ hU hx hy ⟨w, e1⟩ ⟨Φ w, hΦ⟩ rfl, T₁.transport_form h hΓ hU₁ hx₁ hy₁ ⟨_, e2⟩ ⟨R.S.A.E.μ ⟨(R.S.A.X.unit (f y'), Φ w), he⟩, by change R.S.A.P _ = _; rw [u2]; exact hΦ⟩ (by change Φ (R'.S.A.E.μ _) = R.S.A.E.μ _; rw [u1, u2])]
  exact k1

/-- **A decoration at `f(y')` as a decoration at `y'`**: the building is the same. -/
def rep (hy' : y' ∈ U) (d : ModelDeco R bp (f y')) : ModelDeco R' bp y' :=
  (ModelDeco.inTriv ((modelTriv R (f y')).transport h hΓ hy' rfl) ((modelTriv R (f y')).transport h hΓ hy' rfl).mem).symm d

/-- **It is the same decoration in every trivialization.** -/
theorem inTriv_rep (T : ChartTriv R x) (hy : y' ∈ (T.transport h hΓ hU hx).V) (d : ModelDeco R bp (f y')) :
    (show DecoClass bp (T.bld (f y')) from ModelDeco.inTriv (T.transport h hΓ hU hx) hy (rep h hΓ hy.1 d)) = ModelDeco.inTriv T hy.2.1 d := by
  let T₀ := modelTriv R (f y')
  have h1 := ModelDeco.inTriv_act (bp := bp) (R'.S.A.X.src_unit y') (R'.S.A.X.tgt_unit y') (T₀.transport h hΓ hy.1 rfl) (T.transport h hΓ hU hx) (T₀.transport h hΓ hy.1 rfl).mem hy (rep h hΓ hy.1 d)
  rw [ModelDeco.act_unit] at h1
  refine h1.trans ?_
  refine (congrArg _ (Equiv.apply_symm_apply (ModelDeco.inTriv (T₀.transport h hΓ hy.1 rfl) (T₀.transport h hΓ hy.1 rfl).mem) d)).trans ?_
  exact congrArg (fun g : (T₀.bld (f y')).Iso (T.bld (f y')) => DecoClass.mapIso le_rfl (δ.δ 0).pos (δ.δ 0).lt g d) (morIso_transport (hU := hy.1) h hΓ rfl hU hx T₀ T (T₀.transport h hΓ hy.1 rfl).mem hy)

end ModelDeco

/-! ## 4. The orientation at a centre -/

section Centre

variable (hd : ⟦R⟧ = dbarJ _ _ _) (hd' : ⟦R'⟧ = dbarJ _ _ _) (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hF' : R'.S.A.E.IsScFredholmSectionFunctor R'.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) (hsec' : R'.S.A.B.HasScPlusSectionsThrough)
  (hfL : EqOn R'.F (h.toLocalIso.Ψ ∘ R.F ∘ h.toLocalIso.ϕ) U)

/-- The same choices, for the other representative. -/
def CentreSetup.withRep {hs : f x' ∈ R.S.A.X.PObj.smoothSet} (hs' : x' ∈ R'.S.A.X.PObj.smoothSet) (S : CentreSetup R 𝔉 bp hs)
    (M : ChartParam ((S.T.transport h hΓ hU rfl).centrePt (S.T.transport h hΓ hU rfl).mem hs') (KSrc S.T.i.X S.𝒜 S.h) ((mapBundle S.𝒜 S.h).sp 2 le_rfl) (kquad S.T.i.X S.𝒜 S.h))
    (m1 : (show (KSrc S.T.i.X S.𝒜 S.h) 0 → S.T.i.X.Sp 0 from M.g) = (fun p => S.C.fwd (inclK p))) (m2 : (show (KSrc S.T.i.X S.𝒜 S.h) 0 → S.T.i.X.Fm 0 →L[ℝ] _ from M.A) = (fun p => S.Fc.A (S.C.fwd (inclK p))))
    (m3 : (KSrc S.T.i.X S.𝒜 S.h).toBase 1 M.cen = kcen S.T.i.X S.𝒜 S.h) (m4 : (show S.T.i.X.Sp 0 → (KSrc S.T.i.X S.𝒜 S.h) 0 from M.inv) = (fun w => projK (S.C.inv w))) (m5 : M.Bc = S.Fc.B S.T.i.X.center) : CentreSetup R' 𝔉 bp hs' :=
  { S with T := S.T.transport h hΓ hU rfl, M := by { dsimp only [ChartTriv.transport]; exact M }, M_g := by { dsimp only [ChartTriv.transport]; exact m1 }, M_A := by { dsimp only [ChartTriv.transport]; exact m2 }, M_cen := by { dsimp only [ChartTriv.transport]; exact m3 }, M_inv := by { dsimp only [ChartTriv.transport]; exact m4 }, M_Bc := by { dsimp only [ChartTriv.transport]; exact m5 } }

variable {hs : f x' ∈ R.S.A.X.PObj.smoothSet} (hs' : x' ∈ R'.S.A.X.PObj.smoothSet) (S : CentreSetup R 𝔉 bp hs)
    (M : ChartParam ((S.T.transport h hΓ hU rfl).centrePt (S.T.transport h hΓ hU rfl).mem hs') (KSrc S.T.i.X S.𝒜 S.h) ((mapBundle S.𝒜 S.h).sp 2 le_rfl) (kquad S.T.i.X S.𝒜 S.h))
    (m1 : (show (KSrc S.T.i.X S.𝒜 S.h) 0 → S.T.i.X.Sp 0 from M.g) = (fun p => S.C.fwd (inclK p))) (m2 : (show (KSrc S.T.i.X S.𝒜 S.h) 0 → S.T.i.X.Fm 0 →L[ℝ] _ from M.A) = (fun p => S.Fc.A (S.C.fwd (inclK p))))
    (m3 : (KSrc S.T.i.X S.𝒜 S.h).toBase 1 M.cen = kcen S.T.i.X S.𝒜 S.h) (m4 : (show S.T.i.X.Sp 0 → (KSrc S.T.i.X S.𝒜 S.h) 0 from M.inv) = (fun w => projK (S.C.inv w))) (m5 : M.Bc = S.Fc.B S.T.i.X.center)

theorem CentreSetup.deco_withRep : (S.withRep h hΓ hU hs' M m1 m2 m3 m4 m5).deco = ModelDeco.rep h hΓ hU S.deco := by
  have e1 := ModelDeco.inTriv_rep (hU := hU) h hΓ rfl S.T (S.T.transport h hΓ hU rfl).mem S.deco
  have e2 : ModelDeco.inTriv S.T S.T.mem S.deco = transport bp (S.T.pt (f x')).2 S.d.cls := Equiv.apply_symm_apply _ _
  exact (Equiv.symm_apply_eq _).2 (e1.trans e2).symm

include m1 m2 m3 in
/-- **The orientation given by the operator of a setup** in the two parametrizations. -/
theorem CentreSetup.toOrx_rep (hC₀ : IsCompactOperator (S.op.1 - S.M.lin R.F)) (hC : IsCompactOperator (S.op.1 - M.lin R'.F)) :
    h.toLocalIso.orxViaAt hF'.2 hF.2 hfL hsec' hsec hU hs' rfl (S.M.toOrx hF.2 hs hsec hC₀ S.opOr) = M.toOrx hF'.2 hs' hsec' hC S.opOr := by
  let c := h.toLocalIso.innerPt (f x') (h.base.mapsTo hU) hs
  have hc : c.c.φ.source ⊆ U' := h.toLocalIso.innerPt_sub _ _ _
  let G₀ := (KSrc S.T.i.X S.𝒜 S.h) 0
  let F₀ := ((mapBundle S.𝒜 S.h).sp 2 (le_refl 2)) 0
  have hN : Orientation.Near (ContinuousLinearEquiv.refl ℝ G₀) (ContinuousLinearEquiv.refl ℝ F₀) S.op S.op := Orientation.near_of_eq fun _ => rfl
  have hA := tan_mmorT_transport h hΓ hU rfl hs hs' S.M M (m1.trans S.M_g.symm) (m3.trans S.M_cen.symm) c hc
  have hB := fibre_mmorK_transport h hΓ hU rfl hs hs' S.M M (m2.trans S.M_A.symm) (m3.trans S.M_cen.symm) c hc
  have e1 := ChartParam.toOrx_orxViaAt h.toLocalIso c hc hU rfl S.M M hF'.2 hF.2 hfL hsec' hsec hs' hC₀ hC (A := ContinuousLinearEquiv.refl ℝ G₀) (Γ := ContinuousLinearEquiv.refl ℝ F₀) hA hB hN S.opOr
  exact e1.trans (congrArg (M.toOrx hF'.2 hs' hsec' hC) (glue_refl hN S.opOr))

include hd' hF' m1 m2 m3 m4 m5 in
theorem CentreSetup.isCompactOperator_rep : IsCompactOperator (S.op.1 - M.lin R'.F) := by
  have k := (S.withRep h hΓ hU hs' M m1 m2 m3 m4 m5).isCompactOperator_op hd' hF'
  dsimp only [CentreSetup.withRep, CentreSetup.op, ChartTriv.transport] at k ⊢
  exact k

theorem CentreSetup.or_withRep_eq (hC : IsCompactOperator (S.op.1 - M.lin R'.F)) : (S.withRep h hΓ hU hs' M m1 m2 m3 m4 m5).or hd' hF' hsec' = M.toOrx hF'.2 hs' hsec' hC S.opOr := by
  dsimp only [CentreSetup.or, CentreSetup.withRep, CentreSetup.op, CentreSetup.opOr, ChartTriv.transport]
  rfl

theorem CentreSetup.or_withRep : h.toLocalIso.orxViaAt hF'.2 hF.2 hfL hsec' hsec hU hs' rfl (S.or hd hF hsec) = (S.withRep h hΓ hU hs' M m1 m2 m3 m4 m5).or hd' hF' hsec' := by
  have hC := S.isCompactOperator_rep h hΓ hU hd' hF' hs' M m1 m2 m3 m4 m5
  exact (S.toOrx_rep h hΓ hU hF hF' hsec hsec' hfL hs' M m1 m2 m3 (S.isCompactOperator_op hd hF) hC).trans (S.or_withRep_eq h hΓ hU hd' hF' hsec' hs' M m1 m2 m3 m4 m5 hC).symm

include hΓ in
/-- **The orientation of a setup, carried along the local isomorphism**, is the orientation of a setup with the same choices. -/
theorem CentreSetup.exists_transport : ∃ S' : CentreSetup R' 𝔉 bp hs', S'.deco = ModelDeco.rep h hΓ hU S.deco ∧
    h.toLocalIso.orxViaAt hF'.2 hF.2 hfL hsec' hsec hU hs' rfl (S.or hd hF hsec) = S'.or hd' hF' hsec' := by
  obtain ⟨M, m1, m2, m3, m4, m5⟩ := exists_centreParam_transport h hΓ hU rfl hs' S.centred S.C S.Fc
  exact ⟨S.withRep h hΓ hU hs' M m1 m2 m3 m4 m5, S.deco_withRep h hΓ hU hs' M m1 m2 m3 m4 m5, S.or_withRep h hΓ hU hd hd' hF hF' hsec hsec' hfL hs' M m1 m2 m3 m4 m5⟩

include h hΓ in
theorem mem_floorSet_rep (hy : x' ∈ U) : x' ∈ floorSet R' ↔ f x' ∈ floorSet R :=
  (mem_floorSet_iff ((modelTriv R (f x')).transport h hΓ hy rfl) ((modelTriv R (f x')).transport h hΓ hy rfl).mem).trans (mem_floorSet_iff (modelTriv R (f x')) (modelTriv R (f x')).mem).symm

theorem eq_centreOrx_of {R : CRRep δ} {x : R.S.A.Obj} {hx : x ∈ R.S.A.X.PObj.smoothSet} {hd : ⟦R⟧ = dbarJ _ _ _} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough} (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hp : x ∈ floorSet R)
    {d : ModelDeco R bp x} {o : Orx R.F hF.2 x hx} (k : IsCentreOr hd hF hsec 𝔉 hx d o) : o = centreOrx hd hF hsec hx hn hb hp d := by
  obtain ⟨S, rfl, e⟩ := k
  exact e.symm.trans (CentreSetup.or_eq_centreOrx hn hb hp S)

theorem isCentreOr_orxViaAt (hs : f x' ∈ R.S.A.X.PObj.smoothSet) {d : ModelDeco R bp (f x')} {o : Orx R.F hF.2 (f x') hs} (k : IsCentreOr hd hF hsec 𝔉 hs d o) :
    IsCentreOr hd' hF' hsec' 𝔉 hs' (ModelDeco.rep h hΓ hU d) (h.toLocalIso.orxViaAt hF'.2 hF.2 hfL hsec' hsec hU hs' rfl o) := by
  obtain ⟨S, rfl, rfl⟩ := k
  obtain ⟨S', e1, e2⟩ := S.exists_transport h hΓ hU hd hd' hF hF' hsec hsec' hfL hs'
  exact ⟨S', e1, e2.symm⟩

/-- **The orientation at a building with one floor and no nodes** is carried to the one for the other representative. -/
theorem orxViaAt_centreOrx (hn : 2 ≤ n) (hb : 𝔉.IsBased bp) (hs : f x' ∈ R.S.A.X.PObj.smoothSet) (hp : f x' ∈ floorSet R) (hp' : x' ∈ floorSet R') (d : ModelDeco R bp (f x')) :
    h.toLocalIso.orxViaAt hF'.2 hF.2 hfL hsec' hsec hU hs' rfl (centreOrx hd hF hsec hs hn hb hp d) = centreOrx (𝔉 := 𝔉) hd' hF' hsec' hs' hn hb hp' (ModelDeco.rep h hΓ hU d) := by
  exact eq_centreOrx_of hn hb hp' (isCentreOr_orxViaAt h hΓ hU hd hd' hF hF' hsec hsec' hfL hs' hs (isCentreOr_centreOrx hd hF hsec hs hn hb hp d))

end Centre

end SFT

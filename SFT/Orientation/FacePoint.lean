import SFT.Orientation.RetractRead
import SFT.Orientation.CentreParam

/-!
# The orientation of `DET (∂̄_J̃, y)` at the points near a building with several floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 9.2 and §18.3–18.4; *Polyfold and SFT Notes II* (arXiv 1808.04939), Theorem 3.20; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 3.1.7 and 6.2.1.

Let `X` be a chart centred at a building `w` with nodes and interfaces, `r` the retraction with fixed parameters in the space `KSrc` of the parameters and sections, `𝓜` the bundle of the forms with matching conditions on the necks, and `f` the filled section. At a smooth object `y` near `w` with the parameter `p` the
restriction of the linearized filled section to `range Dr(p) → range Γ(p)` is a reading of `Lin (∂̄_J̃, y)`.

* `FaceData`, `FaceData.param`, **`FaceData.reads`**: the parametrization by a retract in coordinates which are not centred at the point, and the reading by a filled section.
* `FaceChart`, `nonempty_faceChart`: the retraction `r`, the bundle `𝓜` and a neighbourhood `N` of the centre, for all points near the centre.
* **`ChartTriv.faceData`**: the parametrization at every smooth object `y` near `w`; **`ChartTriv.reads_face`**: the reading of `Lin (∂̄_J̃, y)` by the linearized filled section; `ChartTriv.exists_fillData_face`: the data of the filler exist.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT

open BuildingDisks NodedSurface Polyfold.SBLocalization ChartData EndSystem EndBundle Building Filler SecCoord RetractBundle SFT.Orientation

/-! ## 1. The parametrization with the bundle in the coordinates centred at a point -/

section Abstract

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X} {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P} {x : X} (p : ChartPoint B x) {G F' : ScBanach} {C O : Set (G 0)}

/-- **The data of a parametrization by a retract in coordinates which are not centred**: `r` the retraction of the base, `𝓜` the bundle of the fibres over its image, `P` the parameter of `x`. -/
structure FaceData (r : ScRetraction G C) (𝓜 : RetractBundle G F' C O) (hrO : r.retract ⊆ O) where
  c : G 0
  c_smooth : c ∈ G.smooth
  c_add : ∀ v, c + v ∈ C ↔ v ∈ C
  P : G 0
  P_smooth : P ∈ G.smooth
  P_mem : P ∈ r.retract
  g : G 0 → p.c.φ.model.E 0
  smooth_g : IsScSmooth (E := G) (F := p.c.φ.model.E) r.U fun u => g (r u)
  maps_g : ∀ u ∈ r.retract, g u ∈ p.c.φ.model.O
  g_P : g P = p.c.φ x
  N : Set (p.c.φ.model.E 0)
  isOpen_N : IsOpen N
  dom_N : IsScDomain p.c.φ.model.E N
  g_mem_N : ∀ u ∈ r.retract, g u ∈ N
  inv : p.c.φ.model.E 0 → G 0
  smooth_inv : IsScSmooth (E := p.c.φ.model.E) (F := G) N inv
  inv_g : ∀ u ∈ r.retract, inv (g u) = u
  g_inv : ∀ w ∈ p.c.φ.model.O ∩ N, inv w ∈ r.retract ∧ g (inv w) = w
  A : G 0 → p.c.F 0 →L[ℝ] F' 0
  smooth_A : ScFibMap (E := G) (F := p.c.F) (F' := F') r.U fun u => A (r u)
  Bc : F' 0 →L[ℝ] p.c.F 0
  A_mem : ∀ k ∈ p.K, A P k ∈ 𝓜.fib ⟨P, hrO P_mem⟩
  Bc_mem : ∀ η ∈ 𝓜.fib ⟨P, hrO P_mem⟩, Bc η ∈ p.K
  Bc_A : ∀ k ∈ p.K, Bc (A P k) = k
  A_Bc : ∀ η ∈ 𝓜.fib ⟨P, hrO P_mem⟩, A P (Bc η) = η

namespace FaceData

variable {p} {r : ScRetraction G C} {𝓜 : RetractBundle G F' C O} {hrO : r.retract ⊆ O} (D : FaceData p r 𝓜 hrO)

theorem exists_z : ∃ z : G 1, G.toBase 1 z = D.P - D.c := (G.toScScale.mem_smooth_iff.1 (Submodule.sub_mem _ D.P_smooth D.c_smooth)) 1

/-- The parameter of `x` in the centred coordinates. -/
def z : G 1 := D.exists_z.choose

theorem toBase_z : G.toBase 1 D.z = D.P - D.c := D.exists_z.choose_spec

theorem add_z : D.c + G.toBase 1 D.z = D.P := by rw [D.toBase_z, add_sub_cancel]

theorem z_smooth : G.toBase 1 D.z ∈ G.smooth := by rw [D.toBase_z]; exact Submodule.sub_mem _ D.P_smooth D.c_smooth

/-- The retraction in the centred coordinates. -/
abbrev rc : ScRetraction G C := trRetr r D.c_smooth D.c_add

/-- The bundle in the centred coordinates. -/
abbrev 𝓜c : RetractBundle G F' C D.rc.retract := 𝓜.tr r D.c_smooth D.c_add hrO

theorem mem_rc {u : G 0} : u ∈ D.rc.retract ↔ D.c + u ∈ r.retract := mem_trRetr_retract r D.c_smooth D.c_add

theorem z_mem : G.toBase 1 D.z ∈ D.rc.retract := D.mem_rc.2 (by rw [D.add_z]; exact D.P_mem)

theorem add_rc (u : G 0) : D.c + D.rc u = r (D.c + u) := add_sub_cancel _ _

theorem smooth_add : IsScSmooth (E := G) (F := G) D.rc.U fun v => D.c + v := (isScSmooth_const_of_mem_smooth D.rc.isScDomain D.c_smooth).add D.rc.isScDomain (isScSmooth_id D.rc.isScDomain)

theorem mem_fib (η : F' 0) : ρ D.𝓜c.R (G.toBase 1 D.z) η = η ↔ η ∈ 𝓜.fib ⟨D.P, hrO D.P_mem⟩ := by
  refine (D.𝓜c.mem_fib (u := ⟨_, D.z_mem⟩)).symm.trans ((𝓜.mem_fib_tr r D.c_smooth D.c_add hrO).trans ?_)
  have e : (⟨D.c + G.toBase 1 D.z, hrO (D.mem_rc.1 D.z_mem)⟩ : O) = ⟨D.P, hrO D.P_mem⟩ := Subtype.ext D.add_z
  exact iff_of_eq (congrArg (fun q => η ∈ 𝓜.fib q) e)

/-- **The parametrization by the retract**, in the coordinates centred at `c`. -/
def param : RetractParam p G F' C where
  U := D.rc.U
  R := D.𝓜c.R
  relOpen := D.rc.relOpen
  ret := D.𝓜c.isRetraction
  cen := D.z
  cen_mem := D.z_mem
  g v := D.g (D.c + v)
  smooth_g := (IsScSmooth.comp D.rc.isScDomain r.isScDomain D.smooth_g D.smooth_add fun v hv => hv).congr D.rc.isScDomain fun v _ => (congrArg D.g (D.add_rc v)).symm
  maps_g u hu := D.maps_g _ (D.mem_rc.1 hu)
  g_cen := by rw [D.add_z, D.g_P]
  N := D.N
  isOpen_N := D.isOpen_N
  g_mem_N u hu := D.g_mem_N _ (D.mem_rc.1 hu)
  inv w := D.inv w - D.c
  smooth_inv := by
    have k1 := p.c.isRetraction.baseRetraction p.c.relOpen |>.relOpen_inter_preimage D.isOpen_N
    have k2 := (r_isScSmooth p.c.relOpen p.c.isRetraction).of_subset k1.isScDomain inter_subset_left
    exact (IsScSmooth.comp k1.isScDomain D.dom_N D.smooth_inv k2 fun w hw => hw.2).sub k1.isScDomain (isScSmooth_const_of_mem_smooth k1.isScDomain D.c_smooth)
  inv_g u hu := by rw [D.inv_g _ (D.mem_rc.1 hu), add_sub_cancel_left]
  g_inv w hw := by
    obtain ⟨h1, h2⟩ := D.g_inv w hw
    exact ⟨D.mem_rc.2 (by rw [add_sub_cancel]; exact h1), by rw [add_sub_cancel, h2]⟩
  A v := D.A (D.c + v)
  smooth_A := (ScFibMap.comp D.rc.relOpen r.relOpen D.smooth_add (fun _ hv => hv) D.smooth_A (ScFibMap.const D.rc.relOpen (ScOperator.id p.c.F))).congr D.rc.relOpen fun v _ => ContinuousLinearMap.ext fun k => congrArg (fun q => D.A q k) (D.add_rc v)
  Bc := D.Bc
  A_mem k hk := by rw [D.add_z]; exact (D.mem_fib _).2 (D.A_mem k hk)
  Bc_mem η hη := D.Bc_mem η ((D.mem_fib η).1 hη)
  Bc_A k hk := by rw [D.add_z]; exact D.Bc_A k hk
  A_Bc η hη := by rw [D.add_z]; exact D.A_Bc η ((D.mem_fib η).1 hη)

/-- The filled section minus the sc⁺-section through its value at the parameter of `x`, in the centred coordinates. -/
def fillSec (Ff : G 0 → F' 0) (v : G 0) : F' 0 := Ff (D.c + v) - 𝓜.shiftSec r D.c (Ff (D.c + G.toBase 1 D.z)) v

/-- **The reading by the filled section** in coordinates which are not centred. -/
theorem reads {f : X → Y} (hf : B.IsScFredholmSection f) {Ff : G 0 → F' 0} (hF : IsScSmooth (E := G) (F := F') r.U Ff) (hFs : ∀ u ∈ r.retract, Ff u = D.A u (p.c.principal f (D.g u)))
    (hs : IsScPlus (E := G) (F := F') D.rc.U (𝓜.shiftSec r D.c (Ff (D.c + G.toBase 1 D.z)))) (hL : (scDeriv (E := G) (F := F') D.rc.U (D.fillSec Ff) D.z).IsFredholm) (d : FillData (scDeriv (E := G) (F := F') D.rc.U (D.fillSec Ff) D.z)) (hp : d.p = D.param.dr) (hq : d.q = D.param.dq) :
    Reads p hf (D.param.tan.trans (D.param.domEq d hp)) (D.param.fibre.trans (D.param.codEq d hq)) (d.resOp hL) := by
  have h1 : IsScSmooth (E := G) (F := F') D.rc.U fun v => Ff (D.c + v) := IsScSmooth.comp D.rc.isScDomain r.isScDomain hF D.smooth_add fun v hv => hv
  refine D.param.reads_resOp hf h1 hs (fun u hu => ?_) D.z_smooth hL d hp hq
  change Ff (D.c + D.rc u) = D.A (D.c + D.rc u) (p.c.principal f (D.g (D.c + D.rc u)))
  rw [D.add_rc]
  exact hFs _ (r.apply_mem_retract hu)

end FaceData

end Abstract

/-! ## 2. The points near a building -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} {𝒞 : ChartData δ → Prop}

attribute [local instance] fintypeFreeX

/-- **The retraction and the bundles near the centre of a chart**, for all points near the centre: `r` is the retraction with fixed parameters, `𝓜` the bundle of the forms with matching conditions on the necks; `C.fwd ∘ inclK` maps the image of `r` onto a neighbourhood of the centre in the parameter set `X.O`, and `Fc.A`, `Fc.B` identify the
fibres of the bundle of the chart with those of `𝓜`. -/
structure FaceChart {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h) (Fc : FibreChange C) (D : X.CRData) (𝒱₀ : Set (X.Sp 0)) (𝒰 : Set ((KSrc X 𝒜 h) 0)) where
  r : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)
  O : Set ((KSrc X 𝒜 h) 0)
  hrO : r.retract ⊆ O
  𝓜 : RetractBundle (KSrc X 𝒜 h) ((mapBundle 𝒜 h).sp 2 le_rfl) (kquad X 𝒜 h) O
  N : Set (X.Sp 0)
  eq_kfix : ∀ p, r p = kfix C p
  dom_sub : r.U ⊆ 𝒰
  retract_eq : r.retract = r.U ∩ C.kcore
  cen_mem : kcen X 𝒜 h ∈ r.retract
  fib : ∀ (p : O) (η : ((mapBundle 𝒜 h).sp 2 le_rfl) 0), η ∈ 𝓜.fib p ↔ ∀ i, hatPar (C.fwd (inclK p.1)).1 i ≠ 0 → HatEq X.β (hatPar (C.fwd (inclK p.1)).1 i) (side C i true η) (side C i false η)
  sec : ∀ u ∈ O, 𝓜.R (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u)))) = (u, Fc.A (C.fwd (inclK u)) (D.s (C.fwd (inclK u))))
  isOpen_N : IsOpen N
  center_mem : X.center ∈ N
  sub_N : N ⊆ 𝒱₀
  smooth_g : IsScSmooth (E := KSrc X 𝒜 h) (F := X.Sp) r.U fun u => C.fwd (inclK (r u))
  maps_g : ∀ u ∈ r.retract, C.fwd (inclK u) ∈ X.O ∩ N
  smooth_inv : IsScSmooth (E := X.Sp) (F := KSrc X 𝒜 h) N fun w => projK (C.inv w)
  inv_g : ∀ u ∈ r.retract, projK (C.inv (C.fwd (inclK u))) = u
  g_inv : ∀ w ∈ X.O ∩ N, projK (C.inv w) ∈ r.retract ∧ C.fwd (inclK (projK (C.inv w))) = w
  A_mem : ∀ (u : (KSrc X 𝒜 h) 0) (hu : u ∈ r.retract) (k : X.Fm 0), (D.model.R (C.fwd (inclK u), k)).2 = k → Fc.A (C.fwd (inclK u)) k ∈ 𝓜.fib ⟨u, hrO hu⟩ ∧ Fc.B (C.fwd (inclK u)) (Fc.A (C.fwd (inclK u)) k) = k
  B_mem : ∀ (u : (KSrc X 𝒜 h) 0) (hu : u ∈ r.retract), ∀ η ∈ 𝓜.fib ⟨u, hrO hu⟩, (D.model.R (C.fwd (inclK u), Fc.B (C.fwd (inclK u)) η)).2 = Fc.B (C.fwd (inclK u)) η ∧ Fc.A (C.fwd (inclK u)) (Fc.B (C.fwd (inclK u)) η) = η

set_option maxHeartbeats 1600000 in
/-- **They exist** in every neighbourhood of the centre. -/
theorem nonempty_faceChart {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h) (Fc : FibreChange C) (D : X.CRData) {𝒱₀ : Set (X.Sp 0)} (h𝒱 : 𝒱₀ ∈ 𝓝 X.center) {𝒰 : Set ((KSrc X 𝒜 h) 0)}
    (h𝒰 : 𝒰 ∈ 𝓝 (kcen X 𝒜 h)) : Nonempty (FaceChart C Fc D 𝒱₀ 𝒰) := by
  obtain ⟨R₁, 𝒱₁, -, -, a3, a4, a5, a6, a7, g1, g2, g3, g4, g5⟩ := C.exists_chart h𝒱
  obtain ⟨R, 𝒱₂, 𝓑, 𝓜, hO, -, -, b3, b4, -, -, -, -, -, -, s11, -, -, s14, s15, s16⟩ := C.exists_bundle_hat Fc D (Filter.univ_mem)
  obtain ⟨-, G₁, hG₁, e₁⟩ := R₁.relOpen
  obtain ⟨-, G₂, hG₂, e₂⟩ := R.relOpen
  have c₁ : kcen X 𝒜 h ∈ G₁ := by rw [a3, e₁] at a4; exact a4.1.1
  have c₂ : kcen X 𝒜 h ∈ G₂ := by rw [b3, e₂] at b4; exact b4.1.1
  obtain ⟨r, Wr, q1, q2, q3, q4, q5, -, q7, q8, -⟩ := exists_retraction_fix (C := C) (inter_mem h𝒰 (inter_mem (hG₁.mem_nhds c₁) (hG₂.mem_nhds c₂)))
  have hr₁ : r.retract ⊆ R₁.retract := fun p hp => by
    rw [q8, q2] at hp; rw [a3, e₁]; exact ⟨⟨(q4 hp.1.1).2.1, hp.1.2⟩, hp.2⟩
  have hr₂ : r.retract ⊆ R.retract := fun p hp => by
    rw [q8, q2] at hp; rw [b3, e₂]; exact ⟨⟨(q4 hp.1.1).2.2, hp.1.2⟩, hp.2⟩
  have hrU : r.U ⊆ R₁.U := fun p hp => by rw [q2] at hp; rw [e₁]; exact ⟨(q4 hp.1).2.1, hp.2⟩
  have hN : IsOpen (𝒱₁ ∩ (fun w => projK (C.inv w)) ⁻¹' Wr) := ((g2 1).isSc0.continuousOn_base).isOpen_inter_preimage a5 q1
  have hgN : ∀ p ∈ r.retract, C.fwd (inclK p) ∈ 𝒱₁ ∩ (fun w => projK (C.inv w)) ⁻¹' Wr := fun p hp => by
    refine ⟨(g4 p (hr₁ hp)).1.1, ?_⟩
    change projK (C.inv (C.fwd (inclK p))) ∈ Wr
    rw [(g4 p (hr₁ hp)).2]
    rw [q8, q2] at hp; exact hp.1.1
  have hB : ∀ (u : (KSrc X 𝒜 h) 0) (hu : u ∈ r.retract) (ξ : X.Fm 0), ξ ∈ 𝓑.fib ⟨u, hr₂ hu⟩ ↔ (D.model.R (C.fwd (inclK u), ξ)).2 = ξ := fun u hu ξ => by
    rw [s11 ⟨u, hr₂ hu⟩, RetractBundle.mem_fib]
  exact ⟨{
    r := r
    O := R.retract
    hrO := hr₂
    𝓜 := 𝓜
    N := 𝒱₁ ∩ (fun w => projK (C.inv w)) ⁻¹' Wr
    eq_kfix := q5
    dom_sub := fun p hp => by rw [q2] at hp; exact (q4 hp.1).1
    retract_eq := q8
    cen_mem := q7
    fib := s14
    sec := s16.choose
    isOpen_N := hN
    center_mem := by rw [← g3]; exact hgN _ q7
    sub_N := fun w hw => a7 hw.1
    smooth_g := IsScSmooth.comp r.isScDomain R₁.isScDomain g1 r.isScSmooth fun v hv => hrU (r.mapsTo hv)
    maps_g := fun u hu => ⟨(g4 u (hr₁ hu)).1.2, hgN u hu⟩
    smooth_inv := g2.of_subset (Orbit.isScDomain_of_isOpen hN) inter_subset_left
    inv_g := fun u hu => (g4 u (hr₁ hu)).2
    g_inv := fun w hw => by
      obtain ⟨h1, h2⟩ := g5 w ⟨hw.2.1, hw.1⟩
      rw [a3, e₁] at h1
      refine ⟨?_, h2⟩
      rw [q8, q2]; exact ⟨⟨hw.2.2, h1.1.2⟩, h1.2⟩
    A_mem := fun u hu k hk => (s15 ⟨u, hr₂ hu⟩).choose_spec.2.1 ⟨u, hr₂ hu⟩ k ((hB u hu k).2 hk)
    B_mem := fun u hu η hη => by
      have h1 := (s15 ⟨u, hr₂ hu⟩).choose_spec.2.2.1 ⟨u, hr₂ hu⟩ η hη
      exact ⟨(hB u hu _).1 h1.1, h1.2⟩ }⟩

namespace ChartTriv

variable [HasProperEmbedding E Q] {𝒬 : PolyfoldData (buildingUniformizers δ 𝒞) (buildingCS δ 𝒞)} [CompactSpace Q] {h𝒞 : HoldsForSmall 𝒞} {H₃ : FibreTransitions δ 𝒞}
  {a : StrongPolyfoldBundle.SectionRep (crBundle 𝒬 h𝒞 H₃)} {x : a.S.A.Obj} (T : ChartTriv a x)

variable {T} {𝒜 : Ambient J (emC T.i.X.L)} {h : (endSystem δ T.i.X.hB).IsSmoothCylMap J.Jtilde T.i.X.B.a T.i.X.B.u}

variable (T) in
/-- The points of the chart in the domain of the trivialization form a neighbourhood of the point of `x`. -/
theorem exists_nhds_domain (hc : (T.pt x).1 = T.i.X.center) : ∃ 𝒱₀ ∈ 𝓝 T.i.X.center, ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V' := by
  have h1 : IsOpen (ULift.up ⁻¹' T.V' : Set T.i.X.O) := T.iso.base.isOpen_target.preimage continuous_uliftUp
  obtain ⟨O', h2, h3⟩ := isOpen_induced_iff.1 h1
  have eV : ∀ p : T.i.X.Space, p ∈ T.V' ↔ p.down.1 ∈ O' := fun p => (Set.ext_iff.1 h3 p.down).symm
  exact ⟨O', h2.mem_nhds (by rw [← hc]; exact (eV _).1 (T.iso.base.mapsTo T.mem)), fun p => (eV p).2⟩

section Point

variable {C : SecCoord T.i.X 𝒜 h} {Fc : FibreChange C} {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V')
  {y : a.S.A.Obj} (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y).1 ∈ Fch.N)

theorem centrePt_z : (T.centrePt hy hys).c.φ.model.E.toBase 1 (T.centrePt hy hys).z = (T.pt y).1 := (T.centrePt hy hys).toBase_z

theorem mem_centrePt_K {k : T.i.X.Fm 0} : k ∈ (T.centrePt hy hys).K ↔ (T.i.D.model.R ((T.pt y).1, k)).2 = k := by
  rw [← centrePt_z hy hys]
  constructor
  · rintro ⟨η, rfl⟩; exact ρ_ρ (T.centrePt hy hys).c.isRetraction (T.centrePt hy hys).mem_O η
  · exact fun e => ⟨k, e⟩

/-- **The parametrization at an object `y` near the centre**, by the retract `r` and the bundle `𝓜`. -/
def faceData : FaceData (T.centrePt hy hys) Fch.r Fch.𝓜 Fch.hrO where
  c := kcen T.i.X 𝒜 h
  c_smooth := kcen_mem_smooth
  c_add := kcen_add_mem
  P := projK (C.inv (T.pt y).1)
  P_smooth := Fch.smooth_inv.mem_smooth hyN (by
    have h1 : (T.centrePt hy hys).c.φ.model.E.toBase 1 (T.centrePt hy hys).z ∈ (T.centrePt hy hys).c.φ.model.E.smooth := (T.centrePt hy hys).z_mem_smoothLvl hys
    rw [centrePt_z hy hys] at h1; exact h1)
  P_mem := (Fch.g_inv _ ⟨(T.pt y).2, hyN⟩).1
  g u := C.fwd (inclK u)
  smooth_g := Fch.smooth_g
  maps_g u hu := T.mem_chart_O.2 ⟨(Fch.maps_g u hu).1, hV _ (Fch.sub_N (Fch.maps_g u hu).2)⟩
  g_P := (Fch.g_inv _ ⟨(T.pt y).2, hyN⟩).2
  N := Fch.N
  isOpen_N := Fch.isOpen_N
  dom_N := Orbit.isScDomain_of_isOpen Fch.isOpen_N
  g_mem_N u hu := (Fch.maps_g u hu).2
  inv w := projK (C.inv w)
  smooth_inv := Fch.smooth_inv
  inv_g := Fch.inv_g
  g_inv w hw := Fch.g_inv w ⟨(T.mem_chart_O.1 hw.1).choose, hw.2⟩
  A u := Fc.A (C.fwd (inclK u))
  smooth_A := (ScFibMap.comp Fch.r.relOpen relOpen_tgtSet Fch.smooth_g (fun _ hv => mem_tgtSet (Fch.maps_g _ (Fch.r.apply_mem_retract hv)).1) Fc.smooth_A (ScFibMap.const Fch.r.relOpen (ScOperator.id T.i.X.Fm))).congr Fch.r.relOpen fun _ _ => ContinuousLinearMap.ext fun _ => rfl
  Bc := Fc.B (C.fwd (inclK (projK (C.inv (T.pt y).1))))
  A_mem k hk := (Fch.A_mem _ (Fch.g_inv _ ⟨(T.pt y).2, hyN⟩).1 k (by rw [(Fch.g_inv _ ⟨(T.pt y).2, hyN⟩).2]; exact (mem_centrePt_K hy hys).1 hk)).1
  Bc_mem η hη := (mem_centrePt_K hy hys).2 (by
    have h1 := (Fch.B_mem _ (Fch.g_inv _ ⟨(T.pt y).2, hyN⟩).1 η hη).1
    rw [(Fch.g_inv _ ⟨(T.pt y).2, hyN⟩).2] at h1 ⊢; exact h1)
  Bc_A k hk := (Fch.A_mem _ (Fch.g_inv _ ⟨(T.pt y).2, hyN⟩).1 k (by rw [(Fch.g_inv _ ⟨(T.pt y).2, hyN⟩).2]; exact (mem_centrePt_K hy hys).1 hk)).2
  A_Bc η hη := (Fch.B_mem _ (Fch.g_inv _ ⟨(T.pt y).2, hyN⟩).1 η hη).2

theorem faceData_c : (faceData Fch hV hy hys hyN).c = kcen T.i.X 𝒜 h := rfl
theorem faceData_P : (faceData Fch hV hy hys hyN).P = projK (C.inv (T.pt y).1) := rfl

/-- **The linearized filled section at a point near the centre is a reading of `Lin (∂̄_J̃, y)`.** If the linearization of `v ↦ f(c + v)` at the parameter `z` of `y` is a Fredholm operator, then there are the data `d` of the filler for the linearization of `v ↦ f(c + v) - s(v)`, where `s` is the sc⁺-section through the value
`f(c + z)`, with the projections `Dr(z)` and `Γ(z)`, and `d.resOp : range Dr(z) → range Γ(z)` is a reading. It is the operator to which the orientations are transported along the path from the operator of the building at the centre. -/
theorem reads_face (ha : ⟦a⟧ = dbarJ 𝒬 h𝒞 H₃) (hF : a.S.A.E.IsScFredholmSectionFunctor a.F) {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hW : 𝒰 ⊆ W)
    (hs : IsScPlus (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U (Fch.𝓜.shiftSec Fch.r (faceData Fch hV hy hys hyN).c (f ((faceData Fch hV hy hys hyN).c + (KSrc T.i.X 𝒜 h).toBase 1 (faceData Fch hV hy hys hyN).z))))
    (hL : (scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z).IsFredholm)
    (d : FillData (scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z)) (hp : d.p = (faceData Fch hV hy hys hyN).param.dr) (hq : d.q = (faceData Fch hV hy hys hyN).param.dq) :
    Reads (T.centrePt hy hys) hF.2 ((faceData Fch hV hy hys hyN).param.tan.trans ((faceData Fch hV hy hys hyN).param.domEq d hp)) ((faceData Fch hV hy hys hyN).param.fibre.trans ((faceData Fch hV hy hys hyN).param.codEq d hq)) (d.resOp hL) := by
  have hrs : Fch.r.U ⊆ W ∩ kquad T.i.X 𝒜 h := fun q hq => by
    obtain ⟨-, G, -, e⟩ := Fch.r.relOpen
    exact ⟨hW (Fch.dom_sub hq), (e.subset hq).2⟩
  refine (faceData Fch hV hy hys hyN).reads hF.2 (hf.smooth.of_subset Fch.r.isScDomain hrs) (fun u hu => ?_) hs hL d hp hq
  have h2 := T.mem_chart_O.2 ⟨(Fch.maps_g u hu).1, hV _ (Fch.sub_N (Fch.maps_g u hu).2)⟩
  obtain ⟨h3, h4⟩ := T.mem_chart_O.1 h2
  have h5 := T.principal_chart ha hF.1.1.1 h3 h4
  have h6 : u ∈ W ∩ C.kcore := by have h1 := hu; rw [Fch.retract_eq] at h1; exact ⟨(hrs h1.1).1, h1.2⟩
  exact (hf.eq_sec u h6).trans (congrArg (Fc.A (C.fwd (inclK u))) h5).symm

/-- **The data of the filler exist** at all smooth objects near the centre at which the linearized filled section is a Fredholm operator. -/
theorem exists_fillData_face {f : (KSrc T.i.X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc T.i.X 𝒜 h) 0)} {s₂ : ℝ} (hf : IsFilledSection Fc T.i.D f W s₂) (hL : LinkNear C) :
    ∃ W' ⊆ W, IsOpen W' ∧ kcen T.i.X 𝒜 h ∈ W' ∧ ∀ {𝒱₀ : Set (T.i.X.Sp 0)} {𝒰 : Set ((KSrc T.i.X 𝒜 h) 0)} (Fch : FaceChart C Fc T.i.D 𝒱₀ 𝒰) (hV : ∀ p : T.i.X.Space, p.down.1 ∈ 𝒱₀ → p ∈ T.V'), 𝒰 ⊆ W' → ∀ {y : a.S.A.Obj} (hy : y ∈ T.V) (hys : y ∈ a.S.A.X.PObj.smoothSet) (hyN : (T.pt y).1 ∈ Fch.N),
      (scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U (fun v => f (kcen T.i.X 𝒜 h + v)) (faceData Fch hV hy hys hyN).z).IsFredholm →
        IsScPlus (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U (Fch.𝓜.shiftSec Fch.r (faceData Fch hV hy hys hyN).c (f ((faceData Fch hV hy hys hyN).c + (KSrc T.i.X 𝒜 h).toBase 1 (faceData Fch hV hy hys hyN).z))) ∧
        (scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z).IsFredholm ∧
        ∃ d : FillData (scDeriv (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U ((faceData Fch hV hy hys hyN).fillSec f) (faceData Fch hV hy hys hyN).z), d.p = (faceData Fch hV hy hys hyN).param.dr ∧ d.q = (faceData Fch hV hy hys hyN).param.dq := by
  obtain ⟨W', w1, w2, w3, w4⟩ := hf.exists_fillData_near_shift hL
  refine ⟨W', w1, w2, w3, fun Fch hV hU _ hy hys hyN hFr => ?_⟩
  obtain ⟨k1, d, hp, hq⟩ := w4 Fch.r Fch.eq_kfix (Fch.dom_sub.trans hU) Fch.retract_eq Fch.hrO Fch.𝓜 Fch.fib Fch.sec (faceData Fch hV hy hys hyN).z (faceData Fch hV hy hys hyN).param.cen_memU (faceData Fch hV hy hys hyN).z_smooth (faceData Fch hV hy hys hyN).z_mem hFr
  have hrs : Fch.r.U ⊆ W ∩ kquad T.i.X 𝒜 h := fun q hq => by
    obtain ⟨-, G, -, e⟩ := Fch.r.relOpen
    exact ⟨w1 (hU (Fch.dom_sub hq)), (e.subset hq).2⟩
  have h1 : IsScSmooth (E := KSrc T.i.X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (faceData Fch hV hy hys hyN).rc.U fun v => f (kcen T.i.X 𝒜 h + v) :=
    IsScSmooth.comp (faceData Fch hV hy hys hyN).rc.isScDomain Fch.r.isScDomain (hf.smooth.of_subset Fch.r.isScDomain hrs) (faceData Fch hV hy hys hyN).smooth_add fun v hv => hv
  exact ⟨k1, isFredholm_scDeriv_sub (faceData Fch hV hy hys hyN).rc.isScDomain h1 k1 (faceData Fch hV hy hys hyN).param.cen_memU (faceData Fch hV hy hys hyN).z_smooth hFr, d, hp, hq⟩

end Point

end ChartTriv

end SFT

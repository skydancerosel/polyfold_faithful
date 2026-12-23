import GWMemoir.P1Kw6
import GWMemoir.P1BunU2

/-!
# The fibre maps for a pointwise change of the fibre coordinate, across the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing,
Theorem 2.50, pp. 49–52), formula (3.9) and §4.4.

Two sections `x₁`, `x₂` of the maps on the two spheres over the pairs `(b, η)`.  A pair of vectors
`F` over `x₁` and a pair of forms `Ω^±` along the maps glued from `x₂` are related if `Ω^±` is `K^±`
times the filled form of `F` away from the node, with complex linear maps `K^±(z)` which are smooth
functions of `z` and of the values of the sections, and if near the node `Ω^±(∂_s)` is a smooth
matrix valued function of the glued maps times the value of the filled form of `F` on `∂_s`.  Then
`Ω^±` is the filled form over `x₂` of a pair `F'`, and `F ↦ F'` is given by a family of fibre maps in
a neighbourhood of a map with a node.

* `P1kwKd`: the data of `K`; `p1kw_far1`: the far part of one sphere;
* `P1kwRel`: the relation of the forms;
* **`p1kw_change`**: the fibre maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)
local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-! ## 1. The far part of one sphere -/

/-- **The data of a family of linear maps `K(z)`** from the tangent space at `ε₁(z, e)` to the one at
`ε₂(z, e)`, where `e` is the value of a section at `z`: it is given in `ℝ³` by `k(z, e)`, and `k`,
`ε₁`, `ε₂` are smooth on the open set `N`. -/
structure P1kwKd (N : Set (S2 × S2)) (k : S2 × S2 → E3 →L[ℝ] E3) (ε₁ ε₂ : S2 × S2 → S2) : Prop where
  isOpen : IsOpen N
  k_smooth : ContMDiffOn (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ k N
  e₁ : ContMDiffOn (𝐈.prod 𝐈) 𝐈 ∞ ε₁ N
  e₂ : ContMDiffOn (𝐈.prod 𝐈) 𝐈 ∞ ε₂ N

/-- `K` at the points `p₁`, `p₂`, `p₃` over `z`: `p_i = ε_i(z, p₃)` and `K` is given by `k(z, p₃)`. -/
def P1kwKat (k : S2 × S2 → E3 →L[ℝ] E3) (ε₁ ε₂ : S2 × S2 → S2) (z p₁ p₂ p₃ : S2)
    (K : E2 →L[ℝ] E2) : Prop :=
  ε₁ (z, p₃) = p₁ ∧ ε₂ (z, p₃) = p₂ ∧ ∀ v : E2, k (z, p₃) (incD p₁ v) = incD p₂ (K v)

section One

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
local notation "SS" => (parDom V W) 0
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- The far form `(1 - θ_S(σ y)) K(σ y) ∘ (H_{c, η} F)(y)`. -/
def p1kwFf {c : ℂ} (hc : c ∈ t4kΛ) (S : ℝ) (σ : S2 → S2) (K : S2 → E2 →L[ℝ] E2)
    (η : Section E2 twoSpheres) (F : Form E2 twoSpheres) : Form E2 sphere3 :=
  p1bvMl (fun y => (1 - p1bxTh S (σ y)) • K (σ y)) ((p1bu1TrN hc η (p1bu1_hU _)).H F)

include hG hs1 hAs in
/-- **The far part of one sphere.**  `σ` is the coordinate of the sphere, the identity or `I_c`, and
`P η` the map on this sphere. -/
theorem p1kw_far1 (h1 : ∀ o, C.A.s0 o = 1) {s₀ : SS} {G : Set SS}
    (hGo : IsOpen G) (hs₀ : s₀ ∈ G) {x₁ x₂ x₃ : SS → (EA) 0}
    (hx₁ : IsScSmooth (E := parDom V W) (F := EA) G x₁)
    (hx₂ : IsScSmooth (E := parDom V W) (F := EA) G x₂)
    (hx₃ : IsScSmooth (E := parDom V W) (F := EA) G x₃) {r : ℝ}
    (hr₁ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₁ s₀) r)
    (hr₂ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₂ s₀) r)
    (hr₃ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₃ s₀) r)
    {c : ℂ} (hc : c ∈ t4kΛ) (hcr : ‖c‖ < r) (hcC : ‖c‖ < ntSpA1 C) {S : ℝ} {σ : S2 → S2}
    (hσ : ContMDiff 𝐈 𝐈 ∞ σ) {P : Section E2 twoSpheres → S2 → S2}
    (hP : ∀ η y, p1nsHt (σ y) ≤ p1nnHs (S + 1) → p1bu1G c η y = P η (σ y))
    {N : Set (S2 × S2)} {k : S2 × S2 → E3 →L[ℝ] E3} {ε₁ ε₂ : S2 × S2 → S2} (Kd : P1kwKd N k ε₁ ε₂)
    (hN : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → (z, P (ηA (x₃ s₀)) z) ∈ N ∧
      ε₂ (z, P (ηA (x₃ s₀)) z) = P (ηA (x₂ s₀)) z) :
    ∃ G' : Set SS, IsOpen G' ∧ s₀ ∈ G' ∧ G' ⊆ G ∧
      ∃ T : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib (V := V) (W := W) G' T ∧
        ∀ s ∈ G', ∀ K : S2 → E2 →L[ℝ] E2,
          (∀ z, p1bxTh S z ≠ 1 → P1kwKat k ε₁ ε₂ z (P (ηA (x₁ s)) z) (P (ηA (x₂ s)) z)
            (P (ηA (x₃ s)) z) (K z)) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 →
            (∀ y : S2, p1kwFf hc S σ K (ηA (x₁ s)) F y ∈
              sphere3.antiLinearForms jStd (p1bu1G c (ηA (x₂ s)) y) y) →
            repC ((p1bu1TrN hc (ηA (x₂ s)) (p1bu1_hU _)).B
              (p1kwFf hc S σ K (ηA (x₁ s)) F) : Form E2 sphTree2.X) (T s w).1 := by
  have hσ2 : ContMDiff (𝐈.prod 𝐈) (𝐈.prod 𝐈) ∞ fun q : S2 × S2 => (σ q.1, q.2) :=
    (hσ.comp contMDiff_fst).prodMk contMDiff_snd
  have hθ : ContMDiff (𝐈.prod 𝐈) 𝓘(ℝ, ℝ) ∞ fun q : S2 × S2 => 1 - p1bxTh S (σ q.1) :=
    contMDiff_const.sub ((contMDiff_p1bxTh S).comp (hσ.comp contMDiff_fst))
  let m : S2 × S2 → E3 →L[ℝ] E3 := fun q => (1 - p1bxTh S (σ q.1)) •
    (p1ollGi ((q.1 : E3), (ε₂ (σ q.1, q.2) : E3))).comp ((k (σ q.1, q.2)).comp
      (p1ollGm ((q.1 : E3), (ε₁ (σ q.1, q.2) : E3))))
  let N₁ : Set (S2 × S2) := (fun q : S2 × S2 => (σ q.1, q.2)) ⁻¹' N ∩
    {q | 0 < (inner ℝ (q.1 : E3) (ε₂ (σ q.1, q.2) : E3) : ℝ)}
  let N₂ : Set (S2 × S2) := {q | p1nnHs (S + 1) < p1nsHt (σ q.1)}
  have hpre : IsOpen ((fun q : S2 × S2 => (σ q.1, q.2)) ⁻¹' N) := Kd.isOpen.preimage hσ2.continuous
  have hN₁ : IsOpen N₁ := by
    have h : ContinuousOn (fun q : S2 × S2 => (inner ℝ (q.1 : E3) (ε₂ (σ q.1, q.2) : E3) : ℝ))
        ((fun q : S2 × S2 => (σ q.1, q.2)) ⁻¹' N) :=
      (continuous_subtype_val.comp continuous_fst).continuousOn.inner
        (continuous_subtype_val.comp_continuousOn
          (Kd.e₂.continuousOn.comp hσ2.continuous.continuousOn fun _ hq => hq))
    exact h.isOpen_inter_preimage hpre (isOpen_Ioi (a := (0 : ℝ)))
  have hN₂ : IsOpen N₂ :=
    isOpen_lt continuous_const (p1bx17_cont.comp (hσ.continuous.comp continuous_fst))
  have hm : ContMDiffOn (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ m (N₁ ∪ N₂) := by
    intro q hq
    refine ContMDiffAt.contMDiffWithinAt ?_
    rcases hq with hq | hq
    · have hqN : (σ q.1, q.2) ∈ N := hq.1
      have c0 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3) ∞ (fun q : S2 × S2 => (q.1 : E3)) q :=
        contMDiff_coe_sphere.contMDiffAt.comp q contMDiffAt_fst
      have c1 : ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun q : S2 × S2 => ε₁ (σ q.1, q.2)) q :=
        ContMDiffAt.comp (g := ε₁) q (Kd.e₁.contMDiffAt (Kd.isOpen.mem_nhds hqN)) (hσ2 q)
      have c2 : ContMDiffAt (𝐈.prod 𝐈) 𝐈 ∞ (fun q : S2 × S2 => ε₂ (σ q.1, q.2)) q :=
        ContMDiffAt.comp (g := ε₂) q (Kd.e₂.contMDiffAt (Kd.isOpen.mem_nhds hqN)) (hσ2 q)
      have c3 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun q : S2 × S2 => k (σ q.1, q.2)) q :=
        ContMDiffAt.comp (g := k) q (Kd.k_smooth.contMDiffAt (Kd.isOpen.mem_nhds hqN)) (hσ2 q)
      have c4 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞
          (fun q : S2 × S2 => p1ollGi ((q.1 : E3), (ε₂ (σ q.1, q.2) : E3))) q :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, E3 × E3)) (g := p1ollGi)
          (f := fun q : S2 × S2 => ((q.1 : E3), (ε₂ (σ q.1, q.2) : E3))) q
          (p1oll_Gi_smooth (r := ((q.1 : E3), (ε₂ (σ q.1, q.2) : E3))) hq.2).contMDiffAt
          (c0.prodMk_space (contMDiff_coe_sphere.contMDiffAt.comp q c2))
      have c5 : ContMDiffAt (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞
          (fun q : S2 × S2 => p1ollGm ((q.1 : E3), (ε₁ (σ q.1, q.2) : E3))) q :=
        ContMDiffAt.comp (I' := 𝓘(ℝ, E3 × E3)) (g := p1ollGm)
          (f := fun q : S2 × S2 => ((q.1 : E3), (ε₁ (σ q.1, q.2) : E3))) q
          p1oll_Gm_smooth.contMDiff.contMDiffAt
          (c0.prodMk_space (contMDiff_coe_sphere.contMDiffAt.comp q c1))
      exact (hθ q).smul (c4.clm_comp (c3.clm_comp c5))
    · refine (contMDiffAt_const (c := (0 : E3 →L[ℝ] E3))).congr_of_eventuallyEq ?_
      filter_upwards [hN₂.mem_nhds hq] with q hq
      change (1 - p1bxTh S (σ q.1)) • _ = (0 : E3 →L[ℝ] E3)
      rw [p1bxTh_one (le_of_lt hq), sub_self, zero_smul]
  have hS₂ := (hr₂ c hc.1 hcr).self_of_nhds.1
  obtain ⟨G₁, hG₁, hu₁, hs₁, T, hT, HT⟩ := p1kw_far C hAs hA hD hG hs1 h1 hGo hs₀ hx₁ hx₂ hx₃ hr₁ hr₂ hr₃
    hc hcr hcC (m := m) (N := N₁ ∪ N₂) (hN₁.union hN₂) (fun y => by
      by_cases hy : p1nsHt (σ y) ≤ p1nnHs (S + 1)
      · left
        obtain ⟨n1, n2⟩ := hN _ hy
        rw [hP _ y hy]
        refine ⟨n1, ?_⟩
        change 0 < (inner ℝ (y : E3) (ε₂ (σ y, P (ηA (x₃ s₀)) (σ y)) : E3) : ℝ)
        rw [n2, ← hP _ y hy]
        linarith [hS₂ y]
      · exact Or.inr (not_le.1 hy)) hm
  have ev : ∀ {x : SS → (EA) 0}, IsScSmooth (E := parDom V W) (F := EA) G x →
      P1bwtRad hA C.δ C.h0 C.hmono hD As (x s₀) r → ∀ᶠ s in 𝓝 s₀,
        P1BvtBase c p1bxIdD (ηA (x s)) p1bxId (p1bxXi c (ηA (x s))) := fun {x} hx hr => by
    filter_upwards [(hx.isSc1.isSc0.continuousOn_base.continuousAt (hGo.mem_nhds hs₀)).eventually
      (hr c hc.1 hcr)] with s h using h.2.1
  obtain ⟨G₀, hG₀s, hG₀o, hs₀'⟩ := _root_.mem_nhds_iff.1 ((ev hx₁ hr₁).and (ev hx₂ hr₂))
  refine ⟨G₁ ∩ G₀, hG₁.inter hG₀o, ⟨hu₁, hs₀'⟩, fun s hs => hs₁ hs.1, T,
    hT.mono (hG₁.inter hG₀o) inter_subset_left, fun s hs K hK F w hF hw hanti => ?_⟩
  obtain ⟨H₁, H₂⟩ := hG₀s hs.2
  refine HT s hs.1 (fun y => (1 - p1bxTh S (σ y)) • K (σ y)) (fun y v => ?_) F w hF hw hanti
  by_cases hθ1 : p1bxTh S (σ y) = 1
  · change (1 - p1bxTh S (σ y)) • (_ : E3) = incD y ((Ring.inverse (p1kwG0 c (ηA (x₂ s)) y) : E2 →L[ℝ] E2)
      ((1 - p1bxTh S (σ y)) • (_ : E2)))
    rw [hθ1, sub_self, zero_smul, zero_smul, map_zero, map_zero]
  · have hy : p1nsHt (σ y) ≤ p1nnHs (S + 1) := by
      by_contra h
      exact hθ1 (p1bxTh_one (not_le.1 h).le)
    obtain ⟨e1, e2, e3⟩ := hK _ hθ1
    have x1 : ncM_localAddition.ex ⟨ncMU y, p1bxXi c (ηA (x₁ s)) y⟩ = P (ηA (x₁ s)) (σ y) :=
      (p1bx8_base_ex H₁ y).trans (hP _ y hy)
    have x2 : ncM_localAddition.ex ⟨ncMU y, p1bxXi c (ηA (x₂ s)) y⟩ = P (ηA (x₂ s)) (σ y) :=
      (p1bx8_base_ex H₂ y).trans (hP _ y hy)
    have g1 := p1oll_Gm_incD y (p1bxXi c (ηA (x₁ s)) y) v
    have g2 := fun u : E2 => p1oll_Gi_incD y (p1bxXi c (ηA (x₂ s)) y) u
    change ncM_ex ⟨y, _⟩ = _ at x1 x2
    rw [x1] at g1
    rw [x2] at g2
    change (1 - p1bxTh S (σ y)) • p1ollGi ((y : E3), (ε₂ (σ y, p1bu1G c (ηA (x₃ s)) y) : E3))
      (k (σ y, p1bu1G c (ηA (x₃ s)) y)
        (p1ollGm ((y : E3), (ε₁ (σ y, p1bu1G c (ηA (x₃ s)) y) : E3)) (incD y v))) =
      incD y (Ring.inverse (p1kwG0 c (ηA (x₂ s)) y)
        ((1 - p1bxTh S (σ y)) • K (σ y) (p1kwG0 c (ηA (x₁ s)) y v)))
    rw [hP _ y hy, e1, e2, ← g1]
    refine Eq.trans ?_ ((congrArg (incD y) (map_smul (Ring.inverse (p1kwG0 c (ηA (x₂ s)) y))
      (1 - p1bxTh S (σ y)) (K (σ y) (p1kwG0 c (ηA (x₁ s)) y v)))).trans (map_smul (incD y) _ _)).symm
    refine congrArg ((1 - p1bxTh S (σ y)) • ·) ?_
    refine Eq.trans ?_ (g2 _).symm
    exact congrArg (p1ollGi ((y : E3), (P (ηA (x₂ s)) (σ y) : E3))) (e3 _)

end One

/-! ## 2. The relation of the forms -/

/-- **The relation between `F` and the forms `Ω^±`** along the maps glued from `η₂`: `K^±` away from
the node, the matrix `f` near the node. -/
structure P1kwRel (S : ℝ) (f : E2 × E2 × ℝ → E2 →L[ℝ] E2) (kp km : S2 × S2 → E3 →L[ℝ] E3)
    (p₁ p₂ m₁ m₂ : S2 × S2 → S2) (b : ℂ) (η₁ η₂ η₃ : Section E2 twoSpheres)
    (F : Form E2 twoSpheres) (ΩP ΩM : Form E2 sphere3) : Prop where
  antiP : ∀ z ∈ p1bxWp b, ΩP z ∈ sphere3.antiLinearForms jStd (p1bxMP b η₂ z) z
  antiM : ∀ w ∈ p1bxWm b, ΩM w ∈ sphere3.antiLinearForms jStd (p1bxMM b η₂ w) w
  farP : ∀ z, p1bxTh S z ≠ 1 → ∃ K : E2 →L[ℝ] E2,
    P1kwKat kp p₁ p₂ z (p1bxPre η₁ (Sum.inl z)) (p1bxPre η₂ (Sum.inl z))
      (p1bxPre η₃ (Sum.inl z)) K ∧ ΩP z = K.comp (p1bxWP b η₁ F z)
  farM : ∀ w, p1bxTh S w ≠ 1 → ∃ K : E2 →L[ℝ] E2,
    P1kwKat km m₁ m₂ w (p1bxPre η₁ (Sum.inr w)) (p1bxPre η₂ (Sum.inr w))
      (p1bxPre η₃ (Sum.inr w)) K ∧ ΩM w = K.comp (p1bxWM b η₁ F w)
  rdP : ∀ p : ℝ × ℝ, zyPS p ∈ p1bxWp b → S < p.1 →
    p1bxTo (p1bxMP b η₂ (zyPS p)) (ΩP (zyPS p) (zyDS p)) =
      f (φp (p1bxMP b η₁ (zyPS p)), φp (p1bxMP b η₂ (zyPS p)), p1bxTh (S + 1) (zyPS p))
        (p1bxTo (p1bxMP b η₁ (zyPS p)) (p1bxWP b η₁ F (zyPS p) (zyDS p)))
  rdM : ∀ p : ℝ × ℝ, zyPS p ∈ p1bxWm b → S < p.1 →
    p1bxTo (p1bxMM b η₂ (zyPS p)) (ΩM (zyPS p) (zyDS p)) =
      f (φp (p1bxMM b η₁ (zyPS p)), φp (p1bxMM b η₂ (zyPS p)), p1bxTh (S + 1) (zyPS p))
        (p1bxTo (p1bxMM b η₁ (zyPS p)) (p1bxWM b η₁ F (zyPS p) (zyDS p)))
  conj : b ≠ 0 → ΩM = zwPull (t4kI b) ΩP

section Aux

variable {b : ℂ} (hb : ‖b‖ < 1 / 2) (η : Section E2 twoSpheres)

include hb in
/-- A pair with filled forms `Ω⁺`, `Ω⁻`. -/
lemma p1kw_exists_aux {ΩP ΩM : Form E2 sphere3} (h : b ≠ 0 → ΩM = zwPull (t4kI b) ΩP) :
    ∃ F₁ : Form E2 twoSpheres, p1bxWP b η F₁ = ΩP ∧ p1bxWM b η F₁ = ΩM := by
  by_cases h0 : b = 0
  · have hn : b ∉ t4kΛ := fun h => h.1 h0
    refine ⟨fun y => match y with
      | Sum.inl z => (Ring.inverse (p1bu1M η z)).comp (ΩP z)
      | Sum.inr w => (p1bxKMi η w).comp (ΩM w), ?_, ?_⟩
    · rw [p1bxWP, dif_neg hn]
      funext z
      have e := Ring.mul_inverse_cancel _ (p1bu1_hU η z)
      exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp (ΩP z)) e
    · rw [p1bxWM, dif_neg hn]
      funext w
      exact congrArg (fun L : E2 →L[ℝ] E2 => L.comp (ΩM w)) (p1bxKM_KMi η w)
  · have hΛ := p1bx11_mem hb h0
    have e : p1bxWP b η ((p1bu1TrN hΛ η (p1bu1_hU η)).B ΩP) = ΩP := by
      rw [p1bxWP, dif_pos hΛ, P1Bu1Tr.HB _ hΛ]
    refine ⟨(p1bu1TrN hΛ η (p1bu1_hU η)).B ΩP, e, ?_⟩
    rw [p1bxWM, dif_pos hΛ, P1Bu1Tr.HB _ hΛ, h h0]

lemma p1kw_id_d (p : S2) : p1bxId.d p = ContinuousLinearMap.id ℝ E2 := mfderiv_id

lemma p1kw_OmP (F : Form E2 twoSpheres) :
    p1hnOmP (fun _ => p1bxId) p1bxIdD b η F = p1bxWP b η F := by
  funext z
  change (p1bxId.d _).comp (zwPull p1bxIdD (p1bxWP b η F) z) = _
  rw [p1kw_id_d, p1bx_pull_id]; rfl

lemma p1kw_OmM (F : Form E2 twoSpheres) :
    p1hnOmM (fun _ => p1bxId) p1bxIdD b η F = p1bxWM b η F := by
  funext z
  change (p1bxId.d _).comp (zwPull p1bxIdD (p1bxWM b η F) z) = _
  rw [p1kw_id_d, p1bx_pull_id]; rfl

variable {c : ℂ} (hc : c ∈ t4kΛ) {S : ℝ}

include hb hc in
/-- The relations `P1hnMix` for the identity. -/
lemma p1kw_mix (hS : 1 ≤ S)
    (hcP : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → zyB c z = 1)
    (hcM : ∀ w, p1nsHt w ≤ p1nnHs (S + 1) → zyB c (t4kI c w) = 0)
    (hbP : b ≠ 0 → ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → zyB b z = 1)
    (hbM : b ≠ 0 → ∀ w, p1nsHt w ≤ p1nnHs (S + 1) → zyB b (t4kI b w) = 0) :
    P1hnMix (fun _ => p1bxId) (fun _ => p1bxId) p1bxId p1bxIdD p1bxIdD b b c η η S := by
  have hlow : ∀ z, p1bxTh S z ≠ 1 → p1nsHt z ≤ p1nnHs (S + 1) := fun z hz => by
    by_contra hh
    exact hz (p1bxTh_one (not_le.1 hh).le)
  have or1 : ∀ z, p1bxTh S z ≠ 1 → b = 0 ∨ zyB b z = 1 := fun z h => by
    by_cases h0 : b = 0
    · exact Or.inl h0
    · exact Or.inr (hbP h0 z (hlow z h))
  have or2 : ∀ w, p1bxTh S w ≠ 1 → b = 0 ∨ zyB b (t4kI b w) = 0 := fun z h => by
    by_cases h0 : b = 0
    · exact Or.inl h0
    · exact Or.inr (hbM h0 z (hlow z h))
  exact ⟨hS, hb, hb, hc, Iff.rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun h w => (t4kI_invol (p1bx11_mem hb h) w).symm, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun z h => ⟨hcP z (hlow z h), hcP z (hlow z h), or1 z h, or1 z h⟩,
    fun w h => ⟨hcM w (hlow w h), hcM w (hlow w h), or2 w h, or2 w h⟩⟩

end Aux

/-! ## 3. The fibre maps -/

section Main

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
local notation "SS" => (parDom V W) 0
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

include hC1 hAs hG hs1 in
/-- **The fibre maps of a pointwise change of the fibre coordinate near a map with a node.**  The
filled form over `x₂` of the pair `F'` is `Ω^±`. -/
theorem p1kw_change {f : E2 × E2 × ℝ → E2 →L[ℝ] E2} (hf : ContDiff ℝ ∞ f) {S : ℝ} (hS : 2 ≤ S)
    (hdisc : P1bx9Disc (p1bvA0 C) S) {G : Set SS} (hG' : IsOpen G) {s₀ : SS} (hs₀ : s₀ ∈ G)
    {b : SS → ℂ} (hb : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G b) (h0 : b s₀ = 0)
    {x₁ x₂ x₃ : SS → (EA) 0} (hx₁ : IsScSmooth (E := parDom V W) (F := EA) G x₁)
    (hx₂ : IsScSmooth (E := parDom V W) (F := EA) G x₂)
    (hx₃ : IsScSmooth (E := parDom V W) (F := EA) G x₃)
    (hn₁ : ∀ᶠ q in 𝓝 s₀, P1bxSmN C.δ C.h0 C.hmono hA hD (x₁ q))
    (hn₂ : ∀ᶠ q in 𝓝 s₀, P1bxSmN C.δ C.h0 C.hmono hA hD (x₂ q)) {r : ℝ} (hr0 : 0 < r)
    (hr₁ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₁ s₀) r)
    (hr₂ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₂ s₀) r)
    (hr₃ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₃ s₀) r)
    {Np Nm : Set (S2 × S2)} {kp km : S2 × S2 → E3 →L[ℝ] E3} {p₁ p₂ m₁ m₂ : S2 × S2 → S2}
    (Kp : P1kwKd Np kp p₁ p₂) (Km : P1kwKd Nm km m₁ m₂)
    (hNp : ∀ z, p1nsHt z ≤ p1nnHs (S + 1) → (z, p1bxPre (ηA (x₃ s₀)) (Sum.inl z)) ∈ Np ∧
      p₂ (z, p1bxPre (ηA (x₃ s₀)) (Sum.inl z)) = p1bxPre (ηA (x₂ s₀)) (Sum.inl z))
    (hNm : ∀ w, p1nsHt w ≤ p1nnHs (S + 1) → (w, p1bxPre (ηA (x₃ s₀)) (Sum.inr w)) ∈ Nm ∧
      m₂ (w, p1bxPre (ηA (x₃ s₀)) (Sum.inr w)) = p1bxPre (ηA (x₂ s₀)) (Sum.inr w)) :
    ∃ (G' : Set SS) (T : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0), IsOpen G' ∧ s₀ ∈ G' ∧ G' ⊆ G ∧
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G' T ∧
      ∀ q ∈ G', ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
        IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
        repC (F : Form E2 sphTree2.X) w.1 → ∀ ΩP ΩM : Form E2 sphere3,
          P1kwRel S f kp km p₁ p₂ m₁ m₂ (b q) (ηA (x₁ q)) (ηA (x₂ q)) (ηA (x₃ q)) F ΩP ΩM →
          ∃ F' : Form E2 twoSpheres,
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F' : Form E2 sphTree2.X) ∧
            repC (F' : Form E2 sphTree2.X) (T q w).1 ∧ p1bxWP (b q) (ηA (x₂ q)) F' = ΩP ∧
            p1bxWM (b q) (ηA (x₂ q)) F' = ΩM := by
  classical
  obtain ⟨c, hc, hcr, hcC, hcP, hcM⟩ := p1buc2_exists_c C hr0 (S + 1)
  obtain ⟨ε, hε, hεb⟩ := p1bx17_small_b (S + 1)
  have cb : ContinuousAt (fun q : SS => b q) s₀ :=
    (hb.isSc1.isSc0.continuousOn_base).continuousAt (hG'.mem_nhds hs₀)
  have hlow : ∀ z, p1bxTh S z ≠ 1 → p1nsHt z ≤ p1nnHs (S + 1) := fun z hz => by
    by_contra hh
    exact hz (p1bxTh_one (not_le.1 hh).le)
  -- the far parts
  obtain ⟨G₁, hG₁, hu₁, hs₁, T₁, hT₁, HT₁⟩ := p1kw_far1 C hAs hA hD hG hs1 hC1 hG' hs₀ hx₁ hx₂ hx₃
    hr₁ hr₂ hr₃ hc hcr hcC (S := S) (σ := fun z => z) contMDiff_id
    (P := fun η z => p1bxPre η (Sum.inl z)) (fun η y hy => p1bx10_G_one η (hcP y hy)) Kp hNp
  obtain ⟨G₂, hG₂, hu₂, hs₂, T₂, hT₂, HT₂⟩ := p1kw_far1 C hAs hA hD hG hs1 hC1 hG' hs₀ hx₁ hx₂ hx₃
    hr₁ hr₂ hr₃ hc hcr hcC (S := S) (σ := fun z => t4kI c z) (t4kI c).contMDiff
    (P := fun η z => p1bxPre η (Sum.inr z)) (fun η y hy => by
      have e := p1bx10_G_zero hc η (hcM _ hy)
      rwa [t4kI_invol hc] at e) Km hNm
  -- the neighbourhood
  have ev₀ : ∀ᶠ q in 𝓝 s₀, q ∈ G := hG'.mem_nhds hs₀
  have hm : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have ev₁ : ∀ᶠ q in 𝓝 s₀, ‖b q‖ < min ε (1 / 2) :=
    cb.norm.eventually (gt_mem_nhds (by change ‖b s₀‖ < _; rw [h0, norm_zero]; exact hm))
  have ev₂ : ∀ᶠ q in 𝓝 s₀, b q ≠ 0 → 2 * S + 8 ≤ glLength (b q) := by
    have h5 : Tendsto (fun q : SS => b q) (𝓝 s₀) (𝓝 (0 : ℂ)) := h0 ▸ cb
    exact h5.eventually (eventually_le_glLength (2 * S + 8))
  obtain ⟨G₀, hG₀s, hG₀, hu₀⟩ := _root_.mem_nhds_iff.1
    (ev₀.and (ev₁.and (ev₂.and (hn₁.and hn₂))))
  have hsub : G₀ ⊆ G := fun q hq => (hG₀s hq).1
  have hd₀ : IsScDomain (parDom V W) G₀ := (relOpen_of_isOpen hG₀).isScDomain
  obtain ⟨T₃, hT₃, HT₃⟩ := p1kw_neck C hC1 hA hD hs1 hf hS hdisc hG₀ (hb.of_subset hd₀ hsub)
    (fun q hq => (hG₀s hq).2.1.trans_le (min_le_right _ _)) (hx₁.of_subset hd₀ hsub)
    (hx₂.of_subset hd₀ hsub) (fun q hq => (hG₀s hq).2.2.2.1) (fun q hq => (hG₀s hq).2.2.2.2)
    (fun q hq => (hG₀s hq).2.2.1)
  have hOo : IsOpen (G₁ ∩ G₂ ∩ G₀) := (hG₁.inter hG₂).inter hG₀
  refine ⟨G₁ ∩ G₂ ∩ G₀, fun q => T₁ q + T₂ q + T₃ q, hOo, ⟨⟨hu₁, hu₂⟩, hu₀⟩, fun q hq => hsub hq.2,
    ((hT₁.mono hOo fun q hq => hq.1.1).add hOo (hT₂.mono hOo fun q hq => hq.1.2)).add hOo
      (hT₃.mono hOo inter_subset_right), fun q hq F w hF hw ΩP ΩM R => ?_⟩
  obtain ⟨-, hbq, -⟩ := hG₀s hq.2
  have hb2 : ‖b q‖ < 1 / 2 := hbq.trans_le (min_le_right _ _)
  have hbε : ‖b q‖ < ε := hbq.trans_le (min_le_left _ _)
  have M := p1kw_mix (b := b q) hb2 (ηA (x₂ q)) hc (S := S) (by linarith) hcP hcM
    (fun h => (hεb _ (p1bx11_mem hb2 h) hbε).1) (fun h => (hεb _ (p1bx11_mem hb2 h) hbε).2)
  obtain ⟨F₁, w1, w2⟩ := p1kw_exists_aux hb2 (ηA (x₂ q)) R.conj
  have o1 : p1hnOmP (fun _ => p1bxId) p1bxIdD (b q) (ηA (x₂ q)) F₁ = ΩP := (p1kw_OmP _ F₁).trans w1
  have o2 : p1hnOmM (fun _ => p1bxId) p1bxIdD (b q) (ηA (x₂ q)) F₁ = ΩM := (p1kw_OmM _ F₁).trans w2
  let Kf : S2 → E2 →L[ℝ] E2 := fun z => if h : p1bxTh S z ≠ 1 then (R.farP z h).choose else 0
  let Kg : S2 → E2 →L[ℝ] E2 := fun z => if h : p1bxTh S z ≠ 1 then (R.farM z h).choose else 0
  have kf : ∀ z (h : p1bxTh S z ≠ 1), P1kwKat kp p₁ p₂ z (p1bxPre (ηA (x₁ q)) (Sum.inl z))
      (p1bxPre (ηA (x₂ q)) (Sum.inl z)) (p1bxPre (ηA (x₃ q)) (Sum.inl z)) (Kf z) ∧
      ΩP z = (Kf z).comp (p1bxWP (b q) (ηA (x₁ q)) F z) := fun z h => by
    have e : Kf z = (R.farP z h).choose := dif_pos h
    rw [e]; exact (R.farP z h).choose_spec
  have kg : ∀ z (h : p1bxTh S z ≠ 1), P1kwKat km m₁ m₂ z (p1bxPre (ηA (x₁ q)) (Sum.inr z))
      (p1bxPre (ηA (x₂ q)) (Sum.inr z)) (p1bxPre (ηA (x₃ q)) (Sum.inr z)) (Kg z) ∧
      ΩM z = (Kg z).comp (p1bxWM (b q) (ηA (x₁ q)) F z) := fun z h => by
    have e : Kg z = (R.farM z h).choose := dif_pos h
    rw [e]; exact (R.farM z h).choose_spec
  -- the far forms are `(1 - θ) Ω^±`
  have g1 : p1kwFf hc S (fun z => z) Kf (ηA (x₁ q)) F =
      p1hnG1 (fun _ => p1bxId) p1bxIdD hc (ηA (x₂ q)) S F₁ := by
    funext z
    refine Eq.trans ?_ ((p1hn3_G1 M F₁ z).trans (by rw [o1])).symm
    by_cases h : p1bxTh S z = 1
    · change ((1 - p1bxTh S z) • Kf z).comp _ = _
      rw [h, sub_self, zero_smul, zero_smul, ContinuousLinearMap.zero_comp]
    · rw [(kf z h).2, p1bx11_WP_far _ hb2 (M.farP z h).2.2.2, ← p1bx10_H_one hc _ (M.farP z h).1 F]
      rfl
  have g2 : p1kwFf hc S (fun z => t4kI c z) Kg (ηA (x₁ q)) F =
      p1hnG2 (fun _ => p1bxId) p1bxIdD hc (ηA (x₂ q)) S F₁ := by
    have e : zwPull (t4kI c) (p1kwFf hc S (fun z => t4kI c z) Kg (ηA (x₁ q)) F) =
        zwPull (t4kI c) (p1hnG2 (fun _ => p1bxId) p1bxIdD hc (ηA (x₂ q)) S F₁) := by
      funext w
      refine Eq.trans ?_ ((p1hn3_G2 M F₁ w).trans (by rw [o2])).symm
      have e1 : zwPull (t4kI c) (p1kwFf hc S (fun z => t4kI c z) Kg (ηA (x₁ q)) F) w =
          ((1 - p1bxTh S (t4kI c (t4kI c w))) • Kg (t4kI c (t4kI c w))).comp
            (zwPull (t4kI c) ((p1bu1TrN hc (ηA (x₁ q)) (p1bu1_hU _)).H F) w) :=
        ContinuousLinearMap.ext fun v => rfl
      refine e1.trans ?_
      have key : ∀ y : S2, y = w → ((1 - p1bxTh S y) • Kg y).comp
          (zwPull (t4kI c) ((p1bu1TrN hc (ηA (x₁ q)) (p1bu1_hU _)).H F) w) =
          (1 - p1bxTh S w) • ΩM w := ?_
      · exact key _ (t4kI_invol hc w)
      rintro y rfl
      by_cases h : p1bxTh S y = 1
      · rw [h, sub_self, zero_smul, zero_smul, ContinuousLinearMap.zero_comp]
      · rw [(kg y h).2, p1bx11_WM_far _ hb2 (M.farM y h).2.2.2,
          p1bx10_H_zero hc _ (M.farM y h).1 F]
        rfl
    have e2 := congrArg (zwPull (t4kI c)) e
    rwa [zwPull_I_I hc, zwPull_I_I hc] at e2
  -- anti-linearity
  have a1 : ∀ y : S2, p1kwFf hc S (fun z => z) Kf (ηA (x₁ q)) F y ∈
      sphere3.antiLinearForms jStd (p1bu1G c (ηA (x₂ q)) y) y := fun y => by
    rw [g1, p1hn3_G1 M F₁ y, o1]
    by_cases h : p1bxTh S y = 1
    · rw [h, sub_self, zero_smul]; exact Submodule.zero_mem _
    · obtain ⟨h1, -, -, h3⟩ := M.farP y h
      rw [p1bx10_G_one _ h1, ← p1bx11_MP_far _ h3]
      exact Submodule.smul_mem _ _ (R.antiP y (h3.imp_right fun h => by rw [h]; exact one_ne_zero))
  have a2 : ∀ y : S2, p1kwFf hc S (fun z => t4kI c z) Kg (ηA (x₁ q)) F y ∈
      sphere3.antiLinearForms jStd (p1bu1G c (ηA (x₂ q)) y) y := fun y => by
    have hyy : t4kI c (t4kI c y) = y := t4kI_invol hc y
    have e3 : p1kwFf hc S (fun z => t4kI c z) Kg (ηA (x₁ q)) F y =
        zwPull (t4kI c) (fun w => (1 - p1bxTh S w) • ΩM w) y := by
      have e4 : zwPull (t4kI c) (p1kwFf hc S (fun z => t4kI c z) Kg (ηA (x₁ q)) F) =
          fun w => (1 - p1bxTh S w) • ΩM w := by
        rw [g2]; funext w; rw [p1hn3_G2 M F₁ w, o2]
      exact ((congrFun (congrArg (zwPull (t4kI c)) e4) y).symm.trans
        (congrFun (zwPull_I_I hc _) y)).symm
    rw [e3]
    by_cases h : p1bxTh S (t4kI c y) = 1
    · have e5 : zwPull (t4kI c) (fun w => (1 - p1bxTh S w) • ΩM w) y = 0 := by
        refine ContinuousLinearMap.ext fun v => ?_
        change ((1 - p1bxTh S (t4kI c y)) • _ : E2) = 0
        rw [h, sub_self, zero_smul]
      rw [e5]; exact Submodule.zero_mem _
    · obtain ⟨h1, -, -, h3⟩ := M.farM _ h
      have e6 := p1bx10_G_zero hc (ηA (x₂ q)) h1
      rw [hyy] at e6
      have h7 := R.antiM (t4kI c y) (h3.imp_right fun h => by rw [h]; exact zero_ne_one)
      rw [p1bx11_MM_far _ hb2 h3, ← e6] at h7
      refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
      have h8 := (NodalSurface.mem_antiLinearForms _ _).1 h7
        (mfderiv 𝐈 𝐈 (t4kI c) y v)
      have h9 := congrArg (fun L : E2 →L[ℝ] E2 => L v) (p1bx17_I_holo c y)
      change mfderiv 𝐈 𝐈 (t4kI c) y (jStdMap y v) =
        jStdMap (t4kI c y) (mfderiv 𝐈 𝐈 (t4kI c) y v) at h9
      change jStdMap _ ((1 - p1bxTh S (t4kI c y)) • ΩM (t4kI c y) (mfderiv 𝐈 𝐈 (t4kI c) y v)) =
        -((1 - p1bxTh S (t4kI c y)) • ΩM (t4kI c y) (mfderiv 𝐈 𝐈 (t4kI c) y (jStdMap y v)))
      rw [h9, map_smul, ← smul_neg]
      exact congrArg ((1 - p1bxTh S (t4kI c y)) • ·) h8
  have r1 := HT₁ q hq.1.1 Kf (fun z h => (kf z h).1) F w hF hw a1
  have r2 := HT₂ q hq.1.2 Kg (fun z h => (kg z h).1) F w hF hw a2
  rw [g1] at r1
  rw [g2] at r2
  obtain ⟨ν, n1, n2, n3, n4⟩ := HT₃ q hq.2 F w hw ΩP ΩM ⟨fun z hz _ => R.antiP z hz,
    fun z hz _ => R.antiM z hz, R.rdP, R.rdM⟩
  have hP : ∀ z ∈ p1bxWp (b q), ν (Sum.inl z) =
      p1bxTh S z • p1bxGaP p1bxId p1bxIdD (b q) (ηA (x₂ q)) F₁ z := fun z hz => by
    rw [n3 z hz, ← o1]; rfl
  have hM : ∀ w ∈ p1bxWm (b q), ν (Sum.inr w) =
      p1bxTh S w • p1bxGaM p1bxId p1bxIdD (b q) (ηA (x₂ q)) F₁ w := fun z hz => by
    rw [n4 z hz, ← o2]; rfl
  refine ⟨p1hnF' (fun _ => p1bxId) (fun _ => p1bxId) p1bxIdD p1bxIdD hc (ηA (x₂ q)) (ηA (x₂ q)) S
    F₁ ν, ?_, (r1.add r2).add n2, ?_⟩
  · have b1 := p1bx_B_anti hc (ηA (x₂ q)) (p1bu1_hU _) a1
    have b2 := p1bx_B_anti hc (ηA (x₂ q)) (p1bu1_hU _) a2
    rw [g1] at b1
    rw [g2] at b2
    exact IsAntiOff.add (X := sphTree2.X) (u := ntCentre2.fold) jStd
      (IsAntiOff.add (X := sphTree2.X) (u := ntCentre2.fold) jStd b1 b2) (p1bvUf_anti n1)
  by_cases hq0 : b q = 0
  · obtain ⟨z1, z2⟩ := p1hn3_zero M hP hM hq0
    have hn : b q ∉ t4kΛ := fun h => h.1 hq0
    rw [o1] at z1
    rw [o2] at z2
    refine ⟨?_, ?_⟩
    · rw [p1bxWP, dif_neg hn]; exact funext z1
    · rw [p1bxWM, dif_neg hn]; exact funext z2
  · have hΛ := p1bx11_mem hb2 hq0
    have z1 := p1hn3_ne M hP hM hq0 hΛ
    rw [o1] at z1
    refine ⟨?_, ?_⟩
    · rw [p1bxWP, dif_pos hΛ]; exact z1
    · rw [p1bxWM, dif_pos hΛ, z1, R.conj hq0]

end Main

end GWMemoir

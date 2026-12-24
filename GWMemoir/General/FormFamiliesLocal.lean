import GWMemoir.General.FormFamilies
import GWMemoir.General.TransitionLocal

/-!
# Families of forms which are sc-smooth near a point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57, Remark 2.58 and the
proof of Proposition 3.39.  A family `F(x) : ℂ → V` of functions, the values of forms in a holomorphic
coordinate, `x` in a sc-Banach space, is *sc-smooth of class `k` near `(x₀, z₀)`*, `ScFormAt`, if the
functions `χ F(x)` with a cut-off `χ` near `z₀`, read on the strip, are a sc-smooth family into the
scale `m ↦ H^{k+m, δ_m}`, `k = 2, 3`, for arbitrary weights `δ`.

* `IsScCyl.scFormAt`: a sc-smooth family on the cylinder composed with a smooth family of local
  diffeomorphisms;
* **`ScFormAt.comp`**: the composition `F(x)(G(θ(x), z))`;
* **`ScFormAt.mulSmooth`**: `Φ(θ(x), z, B(x)(z)) F(x)(z)` for `Φ` smooth and `B` sc-smooth of class `3`
  near the point, as in Theorem 5.7;
* **`exists_isScCyl_of_scFormAt`**: the functions `b F(x) ∘ Ψ` with `b` carried by a compact set.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck GWMemoir.Reparam255

noncomputable section

namespace GWMemoir.General

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-! ## 1. The definition -/

section Defs

variable (k : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {X : ScBanach}

/-- The family `F` is sc-smooth of class `k` on `N` and the disc of radius `ρ` about `z₀`. -/
structure ScFormWith (N : Set (X 0)) (ρ : ℝ) (F : X 0 → ℂ → V) (z₀ : ℂ) : Prop where
  isOpen : IsOpen N
  pos : 0 < ρ
  cyl : IsScCyl δ h0 hmono k N fun x p => chiP p • F x (stripAt z₀ ρ p)

/-- **The family `F` is sc-smooth of class `k` near `(x₀, z₀)`.** -/
def ScFormAt (F : X 0 → ℂ → V) (x₀ : X 0) (z₀ : ℂ) : Prop :=
  ∃ N ρ, x₀ ∈ N ∧ ScFormWith k δ h0 hmono N ρ F z₀

end Defs

variable {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {X : ScBanach}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- **A sc-smooth family on the cylinder composed with a smooth family of local diffeomorphisms.** -/
theorem IsScCyl.scFormAt {N : Set (X 0)} (hN : IsOpen N) {R : X 0 → ℝ × ℝ → V}
    (hR : IsScCyl δ h0 hmono k N R) {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N θ) {x₀ : X 0} (hx₀ : x₀ ∈ N) {g : P × ℂ → ℝ × ℝ} {z₀ : ℂ}
    (hg : ∀ᶠ y in 𝓝 (θ x₀, z₀), ContDiffAt ℝ ∞ g y) (hg0 : g (θ x₀, z₀) ∈ openStrip)
    (hinj : Function.Injective (fderiv ℝ (fun z => g (θ x₀, z)) z₀)) :
    ScFormAt k δ h0 hmono (fun x z => R x (g (θ x, z))) x₀ z₀ := by
  obtain ⟨G, hG, hGg⟩ := exists_contDiff_eventuallyEq hg
  have hGc := hG.continuous
  have hinj' : Function.Injective (fderiv ℝ (fun z => G (θ x₀, z)) z₀) := by
    have : (fun z => G (θ x₀, z)) =ᶠ[𝓝 z₀] fun z => g (θ x₀, z) :=
      (Continuous.prodMk_right (θ x₀)).continuousAt.eventually hGg
    rw [this.fderiv_eq]; exact hinj
  obtain ⟨N₁, hN₁, M₁, hM₁, hNM⟩ := exists_embedding_nhds hG
    (by simp [Complex.finrank_real_complex]) hinj'
  have hst : IsOpen openStrip := isOpen_univ.prod isOpen_Ioo
  have hG0 : G (θ x₀, z₀) ∈ openStrip := by rw [hGg.self_of_nhds]; exact hg0
  obtain ⟨N₂, hN₂, M₂, hM₂, hNM₂⟩ := mem_nhds_prod_iff.1
    (inter_mem hGg (hGc.continuousAt.preimage_mem_nhds (hst.mem_nhds hG0)))
  obtain ⟨B, hBs, hBo, hB0⟩ := _root_.mem_nhds_iff.1 (inter_mem hN₁ hN₂)
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.1 (inter_mem hM₁ hM₂)
  set ρ := ε / 4 with hρdef
  have hρ : 0 < ρ := by positivity
  have hsub : ∀ p ∈ KP, stripAt z₀ ρ p ∈ ball z₀ ε := fun p hp =>
    stripAt_mem_ball hρ (by rw [hρdef]; linarith) hp
  have hc := continuousOn_of_isScSmooth hθ
  refine ⟨N ∩ θ ⁻¹' B, ρ, ⟨hx₀, hB0⟩, hc.isOpen_inter_preimage hN hBo, hρ, ?_⟩
  · have hdom := isScDomain_open (hc.isOpen_inter_preimage hN hBo)
    have hyp : rp255_Hyp KP B (fun y : P × (ℝ × ℝ) => chiP y.2) fun y => G (y.1, stripAt z₀ ρ y.2) := by
      refine ⟨hBo, contDiff_chiP.comp contDiff_snd, fun y hy => chiP_eq_zero_of hy,
        hG.comp (contDiff_fst.prodMk ((contDiff_stripAt z₀ ρ).comp contDiff_snd)), fun p hp => ?_⟩
      have h1 := hNM p (hBs hp).1
      refine ⟨hG.comp (contDiff_const.prodMk (contDiff_stripAt z₀ ρ)), fun a ha b hb hab => ?_,
        fun a ha => det_ne_zero_of_injective ?_, fun a ha => ?_⟩
      · have := h1.1 (hεM (hsub a ha)).1 (hεM (hsub b hb)).1 hab
        have h2 := congrArg (stripInv z₀ ρ) this
        rwa [stripInv_stripAt _ hρ, stripInv_stripAt _ hρ] at h2
      · have h2 : DifferentiableAt ℝ (fun z => G (p, z)) (stripAt z₀ ρ a) :=
          ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) _
        have h3 : DifferentiableAt ℝ (stripAt z₀ ρ) a :=
          ((contDiff_stripAt z₀ ρ).differentiable (by simp)) _
        have h4 : fderiv ℝ (fun x => G (p, stripAt z₀ ρ x)) a =
            (fderiv ℝ (fun z => G (p, z)) (stripAt z₀ ρ a)).comp (fderiv ℝ (stripAt z₀ ρ) a) :=
          fderiv_comp a h2 h3
        rw [h4]
        refine (h1.2 _ (hεM (hsub a ha)).1).comp (Function.LeftInverse.injective
          (g := fderiv ℝ (stripInv z₀ ρ) (stripAt z₀ ρ a)) fun v => ?_)
        have h5 : DifferentiableAt ℝ (stripInv z₀ ρ) (stripAt z₀ ρ a) :=
          ((contDiff_stripInv z₀ ρ).differentiable (by simp)) _
        have h6 := fderiv_comp a h5 h3
        have h7 : stripInv z₀ ρ ∘ stripAt z₀ ρ = id := funext (stripInv_stripAt z₀ hρ)
        rw [h7, fderiv_id] at h6
        exact (congrArg (fun L => L v) h6).symm
      · exact (hNM₂ ⟨(hBs hp).2, (hεM (hsub a ha)).2⟩).2
    refine ((hR.restrict hdom inter_subset_left).reparam hdom
      (IsScSmooth.of_subset hdom inter_subset_left hθ) (fun x hx => hx.2) isCompact_KP
      KP_subset_openStrip hyp).congr fun x hx => funext fun p => ?_
    by_cases hp : p ∈ KP
    · have := (hNM₂ (Set.mk_mem_prod (hBs hx.2).2 (hεM (hsub p hp)).2)).1
      change chiP p • R x (G (θ x, _)) = chiP p • R x (g (θ x, _))
      rw [show G (θ x, stripAt z₀ ρ p) = g (θ x, stripAt z₀ ρ p) from this]
    · change chiP p • _ = chiP p • _
      rw [chiP_eq_zero_of hp, zero_smul, zero_smul]

/-! ## 2. The functions of a family which is sc-smooth near a point -/

section Uses

variable {F F' : X 0 → ℂ → V} {N : Set (X 0)} {ρ : ℝ} {x₀ : X 0} {z₀ : ℂ}

/-- **The functions `b(θ(x), p) F(x)(Ψ(θ(x), p))`** for a family of embeddings `Ψ` of a compact set. -/
theorem ScFormWith.reparam (hF : ScFormWith k δ h0 hmono N ρ F z₀) {N' : Set (X 0)} (hN' : IsOpen N')
    (hsub : N' ⊆ N) {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {B : Set P}
    (hB : IsOpen B) (hθB : ∀ x ∈ N', θ x ∈ B) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ openStrip) {b : P × (ℝ × ℝ) → ℝ} (hb : ContDiff ℝ ∞ b)
    (hbK : ∀ y : P × (ℝ × ℝ), y.2 ∉ K → b y = 0) {Ψ : P × (ℝ × ℝ) → ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨK : ∀ p ∈ B, ∀ a ∈ K, Ψ (p, a) ∈ ball z₀ ρ) (hΨi : ∀ p ∈ B, InjOn (fun a => Ψ (p, a)) K)
    (hΨd : ∀ p ∈ B, ∀ a ∈ K, Function.Injective (fderiv ℝ (fun a => Ψ (p, a)) a)) :
    IsScCyl δ h0 hmono k N' fun x p => b (θ x, p) • F x (Ψ (θ x, p)) := by
  have hdom := isScDomain_open hN'
  have hsq : ∀ p ∈ B, ∀ a ∈ K, stripInv z₀ ρ (Ψ (p, a)) ∈ openStrip ∧
      chiP (stripInv z₀ ρ (Ψ (p, a))) = 1 := fun p hp a ha => by
    have h1 : stripAt z₀ ρ (stripInv z₀ ρ (Ψ (p, a))) ∈ ball z₀ ρ := by
      rw [stripAt_stripInv _ hF.pos]; exact hΨK p hp a ha
    exact ⟨mem_openStrip_of_sq (by linarith [stripAt_sq_le hF.pos h1]),
      chiP_eq_one_of_stripAt hF.pos h1⟩
  have hyp : rp255_Hyp K B b fun y => stripInv z₀ ρ (Ψ y) := by
    refine ⟨hB, hb, hbK, (contDiff_stripInv z₀ ρ).comp hΨ, fun p hp => ?_⟩
    have hs : ContDiff ℝ ∞ fun a => Ψ (p, a) := hΨ.comp (contDiff_const.prodMk contDiff_id)
    refine ⟨(contDiff_stripInv z₀ ρ).comp hs, fun a ha b hb hab => hΨi p hp ha hb ?_,
      fun a ha => det_ne_zero_of_injective ?_, fun a ha => (hsq p hp a ha).1⟩
    · have := congrArg (stripAt z₀ ρ) hab
      simpa only [stripAt_stripInv _ hF.pos] using this
    · have h2 : DifferentiableAt ℝ (fun a => Ψ (p, a)) a := (hs.differentiable (by simp)) _
      have h3 : DifferentiableAt ℝ (stripInv z₀ ρ) (Ψ (p, a)) :=
        ((contDiff_stripInv z₀ ρ).differentiable (by simp)) _
      have h4 : fderiv ℝ (fun x => stripInv z₀ ρ (Ψ (p, x))) a =
          (fderiv ℝ (stripInv z₀ ρ) (Ψ (p, a))).comp (fderiv ℝ (fun a => Ψ (p, a)) a) :=
        fderiv_comp (g := stripInv z₀ ρ) (f := fun a => Ψ (p, a)) a h3 h2
      rw [h4]
      refine (Function.LeftInverse.injective
        (g := fderiv ℝ (stripAt z₀ ρ) (stripInv z₀ ρ (Ψ (p, a)))) fun v => ?_).comp (hΨd p hp a ha)
      have h5 : DifferentiableAt ℝ (stripAt z₀ ρ) (stripInv z₀ ρ (Ψ (p, a))) :=
        ((contDiff_stripAt z₀ ρ).differentiable (by simp)) _
      have h6 := fderiv_comp (Ψ (p, a)) h5 h3
      have h7 : stripAt z₀ ρ ∘ stripInv z₀ ρ = id := funext (stripAt_stripInv z₀ hF.pos)
      rw [h7, fderiv_id] at h6
      exact (congrArg (fun L => L v) h6).symm
  refine ((hF.cyl.restrict hdom hsub).reparam hdom hθ hθB hK hKs hyp).congr fun x hx =>
    funext fun p => ?_
  by_cases hp : p ∈ K
  · rw [(hsq _ (hθB x hx) p hp).2, one_smul, stripAt_stripInv _ hF.pos]
  · rw [hbK (θ x, p) hp, zero_smul, zero_smul]

/-- Restriction to a smaller open set of parameters. -/
lemma ScFormWith.restrict (hF : ScFormWith k δ h0 hmono N ρ F z₀) {N' : Set (X 0)}
    (hN' : IsOpen N') (h : N' ⊆ N) : ScFormWith k δ h0 hmono N' ρ F z₀ :=
  ⟨hN', hF.pos, hF.cyl.restrict (isScDomain_open hN') h⟩

/-- A smaller disc. -/
theorem ScFormWith.shrink (hF : ScFormWith k δ h0 hmono N ρ F z₀) {ρ' : ℝ} (hρ' : 0 < ρ')
    (h : 2 * ρ' < ρ) : ScFormWith k δ h0 hmono N ρ' F z₀ := by
  refine ⟨hF.isOpen, hρ', ?_⟩
  exact hF.reparam (P := ℝ) hF.isOpen subset_rfl (θ := fun _ => 0)
    (isScSmooth_const_val (isScDomain_open hF.isOpen) (0 : ℝ)) isOpen_univ (fun _ _ => mem_univ _)
    isCompact_KP KP_subset_openStrip (b := fun y => chiP y.2) (contDiff_chiP.comp contDiff_snd)
    (fun y hy => chiP_eq_zero_of hy) (Ψ := fun y => stripAt z₀ ρ' y.2)
    ((contDiff_stripAt z₀ ρ').comp contDiff_snd) (fun _ _ a ha => stripAt_mem_ball hρ' h ha)
    (fun _ _ => (Function.LeftInverse.injective (stripInv_stripAt z₀ hρ')).injOn)
    (fun _ _ a _ => injective_fderiv_stripAt z₀ hρ' a)

/-- `F` can be read on arbitrarily small neighbourhoods. -/
theorem ScFormAt.exists_small (hF : ScFormAt k δ h0 hmono F x₀ z₀) {O : Set (X 0 × ℂ)} (hO : O ∈ 𝓝 (x₀, z₀)) :
    ∃ N ρ, x₀ ∈ N ∧ ScFormWith k δ h0 hmono N ρ F z₀ ∧ N ×ˢ ball z₀ (2 * ρ) ⊆ O := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  obtain ⟨N₁, hN₁, M, hM, hNM⟩ := mem_nhds_prod_iff.1 hO
  obtain ⟨N₂, h2, h3, h4⟩ := _root_.mem_nhds_iff.1 hN₁
  obtain ⟨ε, hε, hεM⟩ := Metric.mem_nhds_iff.1 hM
  have hρ := h.pos
  have hm : 0 < min (ρ / 4) (ε / 4) := by positivity
  have hm1 : min (ρ / 4) (ε / 4) ≤ ρ / 4 := min_le_left _ _
  have hm2 : min (ρ / 4) (ε / 4) ≤ ε / 4 := min_le_right _ _
  refine ⟨N ∩ N₂, min (ρ / 4) (ε / 4), ⟨hx, h4⟩,
    (h.shrink hm (by linarith)).restrict (h.isOpen.inter h3) inter_subset_left, fun y hy => ?_⟩
  exact hNM ⟨h2 hy.1.2, hεM (ball_subset_ball (by linarith) hy.2)⟩

theorem ScFormAt.congr (hF : ScFormAt k δ h0 hmono F x₀ z₀)
    (h : ∀ᶠ y : X 0 × ℂ in 𝓝 (x₀, z₀), F y.1 y.2 = F' y.1 y.2) : ScFormAt k δ h0 hmono F' x₀ z₀ := by
  obtain ⟨N, ρ, hx, h1, h2⟩ := hF.exists_small h
  refine ⟨N, ρ, hx, h1.isOpen, h1.pos, h1.cyl.congr fun x hx => funext fun p => ?_⟩
  by_cases hp : p ∈ KP
  · have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 := hp
    have : stripAt z₀ ρ p ∈ ball z₀ (2 * ρ) := by
      rw [mem_ball, dist_eq_norm]
      refine lt_of_pow_lt_pow_left₀ 2 (by linarith [h1.pos]) ?_
      rw [norm_stripAt_sub_sq]
      nlinarith [pow_pos h1.pos 2]
    exact congrArg _ (h2 (Set.mk_mem_prod hx this))
  · rw [chiP_eq_zero_of hp, zero_smul, zero_smul]

/-- **Composition with a smooth family of local diffeomorphisms** (Theorem 2.55). -/
theorem ScFormAt.comp {z₁ : ℂ} (hF : ScFormAt k δ h0 hmono F x₀ z₁) {N' : Set (X 0)} (hN' : IsOpen N')
    (hx₀ : x₀ ∈ N') {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ) {G : P × ℂ → ℂ}
    (hG : ∀ᶠ y in 𝓝 (θ x₀, z₀), ContDiffAt ℝ ∞ G y) (hG0 : G (θ x₀, z₀) = z₁)
    (hinj : Function.Injective (fderiv ℝ (fun z => G (θ x₀, z)) z₀)) :
    ScFormAt k δ h0 hmono (fun x z => F x (G (θ x, z))) x₀ z₀ := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  have hN := h.isOpen.inter hN'
  have hdom := isScDomain_open hN
  have hsm := contDiff_stripInv z₁ ρ
  have h0' : G (θ x₀, z₀) ∈ ball z₁ ρ := by rw [hG0]; exact mem_ball_self h.pos
  have hms : ∀ {z}, z ∈ ball z₁ ρ → stripInv z₁ ρ z ∈ openStrip ∧ chiP (stripInv z₁ ρ z) = 1 :=
    fun {z} hz => by
      have h1 : stripAt z₁ ρ (stripInv z₁ ρ z) ∈ ball z₁ ρ := by
        rw [stripAt_stripInv _ h.pos]; exact hz
      exact ⟨mem_openStrip_of_sq (by linarith [stripAt_sq_le h.pos h1]), chiP_eq_one_of_stripAt h.pos h1⟩
  have key := (h.cyl.restrict hdom inter_subset_left).scFormAt hN
    (IsScSmooth.of_subset hdom inter_subset_right hθ)
    ⟨hx, hx₀⟩ (g := fun y => stripInv z₁ ρ (G y)) (z₀ := z₀)
    (hG.mono fun y hy => hsm.contDiffAt.comp y hy) (hms h0').1 (by
      have h2 : DifferentiableAt ℝ (fun z => G (θ x₀, z)) z₀ :=
        ((hG.self_of_nhds.differentiableAt (by simp)).comp z₀
          (hasFDerivAt_prodMk_right (θ x₀) z₀).differentiableAt)
      have h3 : DifferentiableAt ℝ (stripInv z₁ ρ) (G (θ x₀, z₀)) := (hsm.differentiable (by simp)) _
      have h4 : fderiv ℝ (fun z => stripInv z₁ ρ (G (θ x₀, z))) z₀ =
          (fderiv ℝ (stripInv z₁ ρ) (G (θ x₀, z₀))).comp (fderiv ℝ (fun z => G (θ x₀, z)) z₀) :=
        fderiv_comp (g := stripInv z₁ ρ) (f := fun z => G (θ x₀, z)) z₀ h3 h2
      rw [h4]
      exact (injective_fderiv_stripInv z₁ h.pos _).comp hinj)
  refine key.congr ?_
  have hc : ContinuousAt (fun y : X 0 × ℂ => G (θ y.1, y.2)) (x₀, z₀) := by
    have h5 : ContinuousAt (fun y : X 0 × ℂ => ((θ y.1, y.2) : P × ℂ)) (x₀, z₀) :=
      (((continuousOn_of_isScSmooth hθ).continuousAt (hN'.mem_nhds hx₀)).comp
        (x := (x₀, z₀)) continuousAt_fst).prodMk continuousAt_snd
    exact ContinuousAt.comp (g := G) (f := fun y : X 0 × ℂ => ((θ y.1, y.2) : P × ℂ))
      hG.self_of_nhds.continuousAt h5
  filter_upwards [hc.preimage_mem_nhds (isOpen_ball.mem_nhds h0')] with y hy
  rw [(hms hy).2, one_smul, stripAt_stripInv _ h.pos]

/-- `F` is sc-smooth near all points near `(x₀, z₀)`. -/
theorem ScFormAt.eventually (hF : ScFormAt k δ h0 hmono F x₀ z₀) :
    ∀ᶠ y : X 0 × ℂ in 𝓝 (x₀, z₀), ScFormAt k δ h0 hmono F y.1 y.2 := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  filter_upwards [prod_mem_nhds (h.isOpen.mem_nhds hx) (ball_mem_nhds z₀ h.pos)] with y hy
  have hms : stripAt z₀ ρ (stripInv z₀ ρ y.2) ∈ ball z₀ ρ := by
    rw [stripAt_stripInv _ h.pos]; exact hy.2
  have hs := mem_openStrip_of_sq (p := stripInv z₀ ρ y.2) (by linarith [stripAt_sq_le h.pos hms])
  have key := h.cyl.scFormAt h.isOpen (P := ℝ)
    (θ := fun _ => 0) (isScSmooth_const_val (isScDomain_open h.isOpen) (0 : ℝ)) hy.1
    (g := fun w => stripInv z₀ ρ w.2) (z₀ := y.2)
    (Eventually.of_forall fun w => ((contDiff_stripInv z₀ ρ).comp contDiff_snd).contDiffAt) hs
    (injective_fderiv_stripInv z₀ h.pos _)
  refine key.congr ?_
  filter_upwards [prod_mem_nhds univ_mem (isOpen_ball.mem_nhds hy.2)] with w hw
  have h1 : stripAt z₀ ρ (stripInv z₀ ρ w.2) ∈ ball z₀ ρ := by
    rw [stripAt_stripInv _ h.pos]; exact hw.2
  change chiP _ • F w.1 (stripAt z₀ ρ _) = _
  rw [chiP_eq_one_of_stripAt h.pos h1, one_smul, stripAt_stripInv _ h.pos]

lemma ScFormAt.clm (hF : ScFormAt k δ h0 hmono F x₀ z₀) (L : V →L[ℝ] V') :
    ScFormAt k δ h0 hmono (fun x z => L (F x z)) x₀ z₀ := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  exact ⟨N, ρ, hx, h.isOpen, h.pos,
    (h.cyl.clm L).congr fun x _ => funext fun p => map_smul L _ _⟩

lemma ScFormAt.add (hF : ScFormAt k δ h0 hmono F x₀ z₀) (hF' : ScFormAt k δ h0 hmono F' x₀ z₀) :
    ScFormAt k δ h0 hmono (fun x z => F x z + F' x z) x₀ z₀ := by
  obtain ⟨N, ρ, hx, h⟩ := hF
  obtain ⟨N', ρ', hx', h'⟩ := hF'
  have hm : 0 < min (ρ / 4) (ρ' / 4) := by have := h.pos; have := h'.pos; positivity
  have hm1 : min (ρ / 4) (ρ' / 4) ≤ ρ / 4 := min_le_left _ _
  have hm2 : min (ρ / 4) (ρ' / 4) ≤ ρ' / 4 := min_le_right _ _
  have hN := h.isOpen.inter h'.isOpen
  have g := (h.shrink hm (by linarith [h.pos])).restrict hN inter_subset_left
  have g' := (h'.shrink hm (by linarith [h'.pos])).restrict hN inter_subset_right
  exact ⟨N ∩ N', _, ⟨hx, hx'⟩, hN, hm,
    (g.cyl.add (isScDomain_open hN) g'.cyl).congr fun x _ => funext fun p => (smul_add _ _ _).symm⟩

/-- The composition with a sc-smooth map of the parameters. -/
lemma ScFormAt.compMap (hF : ScFormAt k δ h0 hmono F x₀ z₀) {Y : ScBanach} {U : Set (Y 0)}
    (hU : IsOpen U) {g : Y 0 → X 0} (hg : IsScSmooth U g) {y₀ : Y 0} (hy₀ : y₀ ∈ U)
    (h : g y₀ = x₀) : ScFormAt k δ h0 hmono (fun y => F (g y)) y₀ z₀ := by
  obtain ⟨N, ρ, hx, hN⟩ := hF
  have ho : IsOpen (U ∩ g ⁻¹' N) := (continuousOn_of_isScSmooth hg).isOpen_inter_preimage hU hN.isOpen
  exact ⟨U ∩ g ⁻¹' N, ρ, ⟨hy₀, show g y₀ ∈ N by rw [h]; exact hx⟩, ho, hN.pos,
    hN.cyl.compMap (isScDomain_open hN.isOpen) (isScDomain_open ho)
      (IsScSmooth.of_subset (isScDomain_open ho) inter_subset_left hg) fun y hy => hy.2⟩

/-! ## 3. Multiplication by smooth functions of a family of class three -/

/-- **Multiplication by `Φ(θ(x), z, B(x)(z))`**, `Φ` smooth, `B` sc-smooth of class `3` near the point,
with weights which need not be those of `F`. -/
theorem ScFormAt.mulSmooth [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] (hk2 : 2 ≤ k)
    (hk3 : k ≤ 3) {F : X 0 → ℂ → W} (hF : ScFormAt k δ h0 hmono F x₀ z₀) {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0}
    {emono : StrictMono ε} {B : X 0 → ℂ → V} (hB : ScAt ε e0 emono B x₀ z₀) {N' : Set (X 0)}
    (hN' : IsOpen N') (hx₀ : x₀ ∈ N') {θ : X 0 → P} (hθ : IsScSmooth (F := ScBanach.const P) N' θ)
    {Φ : (P × ℂ) × V → W →L[ℝ] V'} (hΦ : ∀ᶠ y in 𝓝 ((θ x₀, z₀), B x₀ z₀), ContDiffAt ℝ ∞ Φ y) :
    ScFormAt k δ h0 hmono (fun x z => Φ ((θ x, z), B x z) (F x z)) x₀ z₀ := by
  obtain ⟨Φ', hΦ', he⟩ := exists_contDiff_eventuallyEq hΦ
  -- the parameter, the point and the values as one family of class three
  have hid : ScAt ε e0 emono (fun x z => ((θ x, z) : P × ℂ)) x₀ z₀ :=
    scAt_const hN' hx₀ hθ (Φ := fun y => y) (Eventually.of_forall fun _ => contDiffAt_id)
  have hT := hid.prodMk hB
  have hc := hT.continuousAt
  refine ScFormAt.congr (F := fun x z => Φ' ((θ x, z), B x z) (F x z)) ?_ ?_
  · obtain ⟨N, ρ, hx, h⟩ := hF
    obtain ⟨M, ρ', hx', h'⟩ := hT
    have hm : 0 < min (ρ / 4) (ρ' / 8) := by have := h.pos; have := h'.pos; positivity
    have hm1 : min (ρ / 4) (ρ' / 8) ≤ ρ / 4 := min_le_left _ _
    have hm2 : min (ρ / 4) (ρ' / 8) ≤ ρ' / 8 := min_le_right _ _
    set r := min (ρ / 4) (ρ' / 8) with hr
    have hN := h.isOpen.inter h'.isOpen
    have hdom := isScDomain_open hN
    have g := (h.shrink hm (by linarith [h.pos])).restrict hN inter_subset_left
    refine ⟨N ∩ M, r, ⟨hx, hx'⟩, hN, hm, ?_⟩
    -- the family of class three with a cut-off equal to one on `KP`
    obtain ⟨K', e, hK', hKs', he', he0, he1⟩ := exists_strip_cutoff isCompact_KP KP_subset_openStrip
    let η : ℝ × ℝ → ℝ := fun p => Real.smoothTransition (7 - 32 * (p.1 ^ 2 + (p.2 - 1 / 2) ^ 2))
    let K : Set (ℝ × ℝ) := {p | p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 7 / 32}
    have hη : ContDiff ℝ ∞ η := Real.smoothTransition.contDiff.comp (by fun_prop)
    have hη0 : ∀ p, p ∉ K → η p = 0 := fun p hp => Real.smoothTransition.zero_of_nonpos (by
      have : 7 / 32 < p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 := not_le.1 hp
      linarith)
    have hη1 : ∀ p ∈ KP, η p = 1 := fun p hp => Real.smoothTransition.one_of_one_le (by
      have : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 3 / 16 := hp
      linarith)
    have hK : IsCompact K := by
      refine (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 2))
        |>.of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) fun p hp => ?_
      have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 7 / 32 := hp
      constructor <;> constructor <;> nlinarith [sq_nonneg p.1, sq_nonneg (p.2 - 1 / 2)]
    have hKs : K ⊆ openStrip := fun p hp => by
      have hp' : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 ≤ 7 / 32 := hp
      refine ⟨mem_univ _, ?_, ?_⟩ <;> nlinarith [sq_nonneg p.1]
    have h1 : IsScCyl ε e0 emono 3 (N ∩ M) fun x p =>
        η p • (((θ x, stripAt z₀ r p), B x (stripAt z₀ r p)) : (P × ℂ) × V) :=
      h'.reparam (P := ℝ) hN inter_subset_right (θ := fun _ => 0) (isScSmooth_const_val hdom (0 : ℝ))
        isOpen_univ (fun _ _ => mem_univ _) hK hKs (b := fun y => η y.2) (hη.comp contDiff_snd)
        (fun y hy => hη0 _ hy) (Ψ := fun y => stripAt z₀ r y.2)
        ((contDiff_stripAt z₀ r).comp contDiff_snd) (fun _ _ a ha => by
          have ha' : a.1 ^ 2 + (a.2 - 1 / 2) ^ 2 ≤ 7 / 32 := ha
          rw [mem_ball, dist_eq_norm]
          refine lt_of_pow_lt_pow_left₀ 2 h'.pos.le ?_
          rw [norm_stripAt_sub_sq]
          have h3 : r ^ 2 ≤ (ρ' / 8) ^ 2 := by gcongr
          nlinarith [pow_pos h'.pos 2, sq_nonneg r])
        (fun _ _ => (Function.LeftInverse.injective (stripInv_stripAt z₀ hm)).injOn)
        (fun _ _ a _ => injective_fderiv_stripAt z₀ hm a)
    have h2 := IsScCyl.substMixed hk2 hk3 hdom hΦ' (c := fun _ => (0 : (P × ℂ) × V))
      (fun ℓ => by simpa using isScSmooth_const_val hdom (0 : ℝ)) h1 g.cyl
    refine h2.congr fun x _ => funext fun p => ?_
    by_cases hp : p ∈ KP
    · simp only [hη1 p hp, one_smul, zero_add, map_smul]
    · simp only [chiP_eq_zero_of hp, zero_smul, map_zero]
  · filter_upwards [hc.eventually he] with y hy
    exact congrArg (fun L : W →L[ℝ] V' => L (F y.1 y.2)) hy

end Uses

/-! ## 4. Compact sets -/

/-- **Local sc-smoothness gives sc-smoothness with a cut-off**: if `F(x)`, read in the coordinate
`s + it`, is sc-smooth near `(x₀, p)` for all `p` in a compact subset `K` of the open strip, `b F(x)` is
sc-smooth for `x` near `x₀`, for every smooth `b` carried by `K`. -/
theorem exists_isScCyl_of_scFormAt {F : X 0 → ℝ × ℝ → V} {x₀ : X 0} {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hKs : K ⊆ openStrip)
    (hF : ∀ p ∈ K, ScFormAt k δ h0 hmono (fun x z => F x (z.re, z.im)) x₀ (p.1 + p.2 * Complex.I))
    {b : ℝ × ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hbK : ∀ p, p ∉ K → b p = 0) :
    ∃ N : Set (X 0), IsOpen N ∧ x₀ ∈ N ∧ IsScCyl δ h0 hmono k N fun x p => b p • F x p := by
  classical
  let Ψ : ℝ × ℝ → ℂ := fun p => p.1 + p.2 * Complex.I
  have hΨ : ContDiff ℝ ∞ Ψ :=
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)
  have hΨ' : ∀ p, ((Ψ p).re, (Ψ p).im) = p := fun p => by simp [Ψ]
  have hinj : Function.Injective Ψ := fun p q h => by
    rw [← hΨ' p, ← hΨ' q, h]
  have hd : ∀ a, Function.Injective (fderiv ℝ Ψ a) := fun a => by
    let L : ℝ × ℝ →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)).smulRight Complex.I
    have e : Ψ = L := funext fun p => by simp [Ψ, L]
    rw [e, L.fderiv, ← e]; exact hinj
  choose! N ρ hx h using hF
  obtain ⟨t, htc⟩ := hK.elim_nhds_subcover' (fun p _ => Ψ ⁻¹' ball (Ψ p) (ρ p)) fun p hp =>
    hΨ.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (h p hp).pos)
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℝ × ℝ) hK.isClosed
    (fun i : t => Ψ ⁻¹' ball (Ψ i.1.1) (ρ i.1.1)) (fun i => isOpen_ball.preimage hΨ.continuous)
    fun p hp => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 (htc hp)
      obtain ⟨hi1, hi2⟩ := mem_iUnion.1 hi
      exact mem_iUnion.2 ⟨⟨i, hi1⟩, hi2⟩
  have hNo : IsOpen (⋂ i : t, N i.1.1) := isOpen_iInter_of_finite fun i => (h i.1.1 i.1.2).isOpen
  have hdom := isScDomain_open hNo
  refine ⟨⋂ i : t, N i.1.1, hNo, mem_iInter.2 fun i => hx i.1.1 i.1.2, ?_⟩
  have key : ∀ i ∈ (Finset.univ : Finset t), IsScCyl δ h0 hmono k (⋂ i : t, N i.1.1) fun x p =>
      (f i p * b p) • F x p := fun i _ => by
    have hfs : ContDiff ℝ ∞ (f i) := (f i).contMDiff.contDiff
    have h1 := (h i.1.1 i.1.2).reparam (P := ℝ) hNo (iInter_subset _ i) (θ := fun _ => 0)
      (isScSmooth_const_val hdom (0 : ℝ)) isOpen_univ (fun _ _ => mem_univ _)
      (hK.inter_left (isClosed_tsupport (f i))) (inter_subset_right.trans hKs)
      (b := fun y => f i y.2 * b y.2) ((hfs.mul hb).comp contDiff_snd) (fun y hy => by
        by_cases h1 : y.2 ∈ K
        · change f i y.2 * b y.2 = 0
          rw [image_eq_zero_of_notMem_tsupport fun h2 => hy ⟨h2, h1⟩, zero_mul]
        · change f i y.2 * b y.2 = 0
          rw [hbK _ h1, mul_zero]) (Ψ := fun y => Ψ y.2) (hΨ.comp contDiff_snd)
      (fun _ _ a ha => hf i ha.1) (fun _ _ => hinj.injOn) (fun _ _ a _ => hd a)
    refine h1.congr fun x _ => funext fun p => ?_
    change (f i p * b p) • F x ((Ψ p).re, (Ψ p).im) = _
    rw [hΨ']
  refine (IsScCyl.sum hdom Finset.univ key).congr fun x _ => funext fun p => ?_
  rw [← Finset.sum_smul, ← Finset.sum_mul]
  by_cases hp : p ∈ K
  · have e : ∑ i, f i p = 1 := by
      rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one hp
    rw [e, one_mul]
  · rw [hbK p hp, mul_zero]

end GWMemoir.General

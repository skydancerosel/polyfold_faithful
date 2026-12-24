import GWMemoir.General.LiftedFormGluing

/-!
# The maps `Γ` and `δ` of the lifted family depend sc-smoothly on the parameters

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, formula (3.9),
`Ξ = Γ[⊕_a exp_u(η), ⊕_a u] ∘ ⊕̂_a(ξ) ∘ δ(a, v)`.

* `exists_surfScAt_glueSection`: the glued sections `⊕_{a(z)} η(z)` are sc-smooth near every point of `S°`
  which is not nodal, in a chart of `Q`;
* **`SurfFormAt.transport`**, **`SurfFormAt.transport_inverse`**: the families of forms `Γ[exp_w(ζ), w] ∘ Ξ` and
  `Γ[exp_w(ζ), w]⁻¹ ∘ Ξ`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Module
open scoped ContDiff Manifold
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart SmallDiskStructure

private instance finrankE2 : Fact (Module.finrank ℝ E2 = 2) := ⟨by simp [E2]⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {m : ℕ} {S : NodalSurface m} {X : ScBanach}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {k : ℕ} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {ε : ℕ → ℝ} {e0 : 0 ≤ ε 0} {emono : StrictMono ε} {x₀ : X 0} {y₀ : S.S}

/-! ## 1. The glued sections -/

/-- The reading of a family of sections along `w(z)` in another chart of `Q`. -/
theorem SurfScAt.rd_chart {w : X 0 → S.S → Q} {ζ : X 0 → S.S → E}
    (hw : SurfScAt (A := E2) (E := E) ε e0 emono w x₀ y₀) {ψ ψ' : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hψ' : ψ' ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    (h1 : w x₀ y₀ ∈ ψ.source) (h2 : w x₀ y₀ ∈ ψ'.source)
    (hζ : SurfScAt (A := E2) (E := E) ε e0 emono (fun z y => rd ψ (w z y) (ζ z y)) x₀ y₀)
    {N : Set (X 0)} (hN : IsOpen N) (hx₀ : x₀ ∈ N) :
    SurfScAt (A := E2) (E := E) ε e0 emono (fun z y => rd ψ' (w z y) (ζ z y)) x₀ y₀ := by
  have hθ : IsScSmooth (F := ScBanach.const ℝ) N fun _ => (0 : ℝ) :=
    isScSmooth_const_val (isScDomain_open hN) (0 : ℝ)
  have a1 : SurfScAt (A := E2) (E := E) ε e0 emono (fun z y => ψ (w z y)) x₀ y₀ := by
    refine hw.smooth hN hx₀ hθ (Φ := fun v : (ℝ × S.S) × Q => ψ v.2) ?_
    have t : Tendsto (fun v : (ℝ × S.S) × Q => v.2) (𝓝 (((0 : ℝ), y₀), w x₀ y₀)) (𝓝 (w x₀ y₀)) :=
      continuousAt_snd
    filter_upwards [t.eventually (ψ.open_source.mem_nhds h1)] with v hv
    exact ContMDiffAt.comp v (contMDiffAt_of_mem_maximalAtlas hψ hv) contMDiffAt_snd
  have a2 := (a1.prodMk hζ).smooth hN hx₀ hθ (Φ := fun v : (ℝ × S.S) × (E × E) => chg ψ ψ' v.2.1 v.2.2) (by
    have t : Tendsto (fun v : (ℝ × S.S) × (E × E) => v.2.1) (𝓝 (((0 : ℝ), y₀),
        (ψ (w x₀ y₀), rd ψ (w x₀ y₀) (ζ x₀ y₀)))) (𝓝 (ψ (w x₀ y₀))) :=
      (continuous_fst.comp continuous_snd).continuousAt
    have n2 : ∀ᶠ e in 𝓝 (ψ (w x₀ y₀)), e ∈ ψ.target ∧ ψ.symm e ∈ ψ'.source := by
      refine Filter.Eventually.and (ψ.open_target.mem_nhds (ψ.map_source h1))
        ((ψ.continuousAt_symm (ψ.map_source h1)).eventually (ψ'.open_source.mem_nhds ?_))
      rwa [ψ.left_inv h1]
    filter_upwards [t.eventually n2] with v hv
    have b1 : ContDiffAt ℝ ∞ (fun e : E × E => chg ψ ψ' e.1 e.2) v.2 :=
      (ContDiffAt.comp v.2 (contDiffAt_chg hψ hψ' hv.1 hv.2) contDiffAt_fst).clm_apply contDiffAt_snd
    exact ContMDiffAt.comp (I' := 𝓘(ℝ, E × E)) (g := fun e : E × E => chg ψ ψ' e.1 e.2) v
      b1.contMDiffAt contMDiffAt_snd)
  refine a2.congr ?_
  filter_upwards [hw.1.eventually (ψ.open_source.mem_nhds h1), hw.1.eventually (ψ'.open_source.mem_nhds h2)]
    with v h3 h4
  exact (rd_trans hψ hψ' h3 h4 _).symm

section Glued

variable {u : S.S → Q} {A : HolAtlas (E := E) S u} {𝒟 : SmallDiskStructure S} {β : ℝ → ℝ}

/-- **The glued sections `⊕_{a(z)} η(z)` are sc-smooth** near every point of `S°` which is not nodal, read in
a chart of `Q`. -/
theorem exists_surfScAt_glueSection (h : 𝒟.IsGluingData A) (hβ : IsCutoff β)
    (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)
    {N : Set (X 0)} (hN : IsOpen N) (hx₀ : x₀ ∈ N) {θ : X 0 → P}
    (hθ : IsScSmooth (F := ScBanach.const P) N θ) {C : P → (S.nodes → ℂ)} (hC : ContDiff ℝ ∞ C)
    {a : X 0 → GluingPar S} (hc : ∀ z ∈ N, (a z).toPlumbing.1 = C (θ z)) {η : X 0 → Section E S}
    (hη1 : ∀ z ∈ N, IsContSection u (η z)) (hη2 : ∀ z ∈ N, IsMatchingSection S (η z))
    (hη : ∀ y ∉ nodalPts S, ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q, u y ∈ ψ.source ∧
      SurfScAt (A := E2) (E := E) ε e0 emono (fun z p => rd ψ (u p) (η z p)) x₀ y) {p₀ : S.S}
    (hp : p₀ ∈ 𝒟.dom (a x₀).toPlumbing) (hn : p₀ ∉ nodalPts S) :
    ∃ ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q,
      𝒟.gluedMap (a x₀).toPlumbing β A.neckQ u (𝒟.proj (a x₀).toPlumbing p₀) ∈ ψ.source ∧
      SurfScAt (A := E2) (E := E) ε e0 emono (fun z p =>
        rd ψ (𝒟.gluedMap (a z).toPlumbing β A.neckQ u (𝒟.proj (a z).toPlumbing p))
          (𝒟.glueSection A β (a z) (η z) (𝒟.proj (a z).toPlumbing p))) x₀ p₀ := by
  have hcL := longNecks_toPlumbing (a x₀)
  have hNx : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀), w.1 ∈ N := continuousAt_fst.eventually (hN.mem_nhds hx₀)
  have hdom := eventually_mem_dom_family (c := fun z => (a z).toPlumbing) hN hx₀ hθ hC hc hp hn
  have hconst : ∀ y : S.S, SurfScAt (A := E2) (E := E) ε e0 emono (fun _ : X 0 => u) x₀ y := fun y =>
    surfScAt_const (Φ := fun w : P × S.S => u w.2) hN hx₀ hθ (Eventually.of_forall fun w =>
      ContMDiffAt.comp w hu.contMDiffAt contMDiffAt_snd)
  by_cases hcase : ∀ x, (a x₀).toPlumbing.at' x ≠ 0 → p₀ ∉ 𝒟.disk x 1
  · -- off the glued discs
    obtain ⟨ψ, hψ, h1, h2⟩ := hη p₀ hn
    have key : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀),
        𝒟.gluedMap (a w.1).toPlumbing β A.neckQ u (𝒟.proj (a w.1).toPlumbing w.2) = u w.2 ∧
          𝒟.glueSection A β (a w.1) (η w.1) (𝒟.proj (a w.1).toPlumbing w.2) = η w.1 w.2 := by
      filter_upwards [hNx, hdom, eventually_radius_le_family (c := fun z => (a z).toPlumbing) hN hx₀ hθ hC hc
        hcL hcase hn] with w h1 h2 h3
      have h4 : ∀ x, (a w.1).toPlumbing.at' x ≠ 0 → w.2 ∈ 𝒟.disk x 1 →
          (logE (𝒟.chart x w.2)).1 ≤ HolAtlas.lenAt (a w.1).1 x / 2 - 1 := fun x h0 hx => by
        have h5 := h3 x h0 hx
        rwa [radius_at h0, radius_eq_logE (relAt_of_mem_dom h2 h0 hx).chart_ne_zero] at h5
      have e1 := gluedMap_near (u := u) h hβ h2 h4
      refine ⟨e1, ?_⟩
      by_cases hz : ∃ x, (a w.1).toPlumbing.at' x ≠ 0 ∧ w.2 ∈ 𝒟.disk x 1
      · obtain ⟨x, h0, hx⟩ := hz
        have e2 := glueSection_neck (A := A) h hβ hu.continuous (hη1 _ h1) (hη2 _ h1) (relAt_of_mem_dom h2 h0 hx)
        rw [weight_eq_one hβ (h3 x h0 hx), sub_self, zero_smul, add_zero, one_smul, e1] at e2
        exact HolAtlas.rd_injective (A.neckQ_mem x) (A.neck_image x _ (by rw [h.neck]; exact hx.1)) e2
      · exact glueSection_core h hβ hu.continuous (hη1 _ h1) (hη2 _ h1)
          ((HolAtlas.mem_glueCore_iff_disk h).2 fun x h0 h' => hz ⟨x, h0, h'⟩)
    refine ⟨ψ, hψ, ?_, h2.congr ?_⟩
    · have := key.self_of_nhds.1; dsimp only at this; rw [this]; exact h1
    · filter_upwards [key] with w hw
      rw [hw.1, hw.2]
  -- on a glued disc
  push Not at hcase
  obtain ⟨x, h0x, hx⟩ := hcase
  have hR := relAt_of_mem_dom hp h0x hx
  have ht : 𝒟.trans (a x₀).toPlumbing x p₀ ∉ nodalPts S :=
    nodal_notMem_disk hR.symm.1 hR.symm.mem_dom hR.symm.2.1
  obtain ⟨G, wt, hGt, hwtt, hG, hinj, hwt⟩ := exists_neck_transition (c := fun z => (a z).toPlumbing) hN hx₀ hθ
    hC hc hβ h0x hx hp
  have hval : ∀ {p : S.S}, p ∉ nodalPts S → u p ∈ (A.neckQ x).source →
      SurfScAt (A := E2) (E := E) ε e0 emono (fun z p => rd (A.neckQ x) (u p) (η z p)) x₀ p := fun {p} h1 h2 => by
    obtain ⟨ψ, hψ, h3, h4⟩ := hη p h1
    exact SurfScAt.rd_chart (w := fun _ => u) (hconst p) hψ (A.neckQ_mem x) h3 h2 h4 hN hx₀
  have v1 := hval hn (A.neck_image x p₀ (by rw [h.neck]; exact hx.1))
  have v2 : SurfScAt (A := E2) (E := E) ε e0 emono
      (fun z p => rd (A.neckQ x) (u (G (θ z, p))) (η z (G (θ z, p)))) x₀ p₀ := by
    refine SurfScAt.comp (F := fun z p => rd (A.neckQ x) (u p) (η z p)) (y₀ := G (θ x₀, p₀)) (hval ?_ ?_)
      hN hx₀ hθ hG rfl hinj (Φ := fun w : (P × S.S) × E => w.2) (Eventually.of_forall fun _ => contMDiffAt_snd)
    · rw [hGt x₀ hx₀]; exact ht
    · rw [hGt x₀ hx₀, ← SmallDiskStructure.neckQ_partner]
      exact A.neck_image _ _ (by rw [h.neck]; exact hR.symm.2.1.1)
  refine ⟨A.neckQ x, A.neckQ_mem x, gluedMap_mem_source h hβ h0x hp hx, ?_⟩
  refine ((v1.prodMk v2).smooth hN hx₀ hθ (Φ := fun w : (P × S.S) × (E × E) =>
      wt w.1 • w.2.1 + (1 - wt w.1) • w.2.2) ?_).congr ?_
  · have t : Tendsto (fun w : (P × S.S) × (E × E) => w.1) (𝓝 ((θ x₀, p₀), (rd (A.neckQ x) (u p₀) (η x₀ p₀),
        rd (A.neckQ x) (u (G (θ x₀, p₀))) (η x₀ (G (θ x₀, p₀)))))) (𝓝 (θ x₀, p₀)) := continuousAt_fst
    filter_upwards [t.eventually hwt] with w hw
    have a0 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, ℝ) ∞
      (fun w : (P × S.S) × (E × E) => wt w.1) w := ContMDiffAt.comp (g := wt) (f := Prod.fst) w hw contMDiffAt_fst
    have a1 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E) ∞
      (fun w : (P × S.S) × (E × E) => w.2.1) w :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E × E)) w contDiff_fst.contMDiff.contMDiffAt contMDiffAt_snd
    have a2 : ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E) ∞
      (fun w : (P × S.S) × (E × E) => w.2.2) w :=
      ContMDiffAt.comp (I' := 𝓘(ℝ, E × E)) w contDiff_snd.contMDiff.contMDiffAt contMDiffAt_snd
    exact (a0.smul a1).add ((contMDiffAt_const.sub a0).smul a2)
  · have h0' : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀), (a w.1).toPlumbing.at' x ≠ 0 :=
      (continuousAt_fst (p := (x₀, p₀))).eventually
        ((continuousAt_plumbing hN hx₀ hθ hC hc x).eventually_ne h0x)
    have h1' : ∀ᶠ w : X 0 × S.S in 𝓝 (x₀, p₀), w.2 ∈ 𝒟.disk x 1 :=
      continuousAt_snd.eventually ((isOpen_disk x 1).mem_nhds hx)
    filter_upwards [hNx, h0', h1', hdom] with w h1 h2 h3 h4
    rw [glueSection_neck h hβ hu.continuous (hη1 _ h1) (hη2 _ h1) (relAt_of_mem_dom h4 h2 h3), ← hGt _ h1,
      ← hwtt _ h1]

end Glued

/-! ## 2. The maps `Γ` -/

section Transport

/-- The map `Γ[exp_p(v), p] : T_pQ → T_{exp_p(v)}Q`. -/
def transportMap (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (x : TangentBundle 𝓘(ℝ, E) Q) :
    E →L[ℝ] E := L.transport J x.proj x.2

/-- The inverse `Γ[exp_p(v), p]⁻¹ : T_{exp_p(v)}Q → T_pQ` of the map `Γ`. -/
def transportInv (J : AlmostComplexStructure E Q) (L : LocalAddition E Q) (x : TangentBundle 𝓘(ℝ, E) Q) :
    E →L[ℝ] E := Ring.inverse (transportMap J L x)

lemma transportInv_comp {J : AlmostComplexStructure E Q} {L : LocalAddition E Q}
    {x : TangentBundle 𝓘(ℝ, E) Q} (hx : x ∈ transportUnits L J) :
    (transportInv J L x).comp (transportMap J L x) = ContinuousLinearMap.id ℝ E :=
  Ring.inverse_mul_cancel _ hx.2

variable {w : X 0 → S.S → Q} {Ξ : X 0 → S.S → E2 →L[ℝ] E} {ζ : X 0 → S.S → E} (J : AlmostComplexStructure E Q)
  (L : LocalAddition E Q) (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
  (hw : SurfScAt (A := E2) (E := E) ε e0 emono w x₀ y₀) {ψ : OpenPartialHomeomorph Q E}
  (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hs : w x₀ y₀ ∈ ψ.source)
  (hζ : SurfScAt (A := E2) (E := E) ε e0 emono (fun z y => rd ψ (w z y) (ζ z y)) x₀ y₀)
  {N : Set (X 0)} (hN : IsOpen N) (hx₀ : x₀ ∈ N)

private lemma contMDiffAt_inTC_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {f g : TangentBundle 𝓘(ℝ, E) Q → Q} {Γ : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E}
    {b : M → TangentBundle 𝓘(ℝ, E) Q} {n : M}
    (hΓ : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC f g Γ (b n)) (b n))
    (hb : ContMDiffAt I 𝓘(ℝ, E).tangent ∞ b n) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC (fun x => f (b x)) (fun x => g (b x)) (fun x => Γ (b x)) n) n :=
  hΓ.comp n hb

include hw hψ hs hζ hN hx₀ in
private lemma surfScAt_tangent : SurfScAt (A := E2) (E := E × E) ε e0 emono
    (fun z y => (ψ (w z y), rd ψ (w z y) (ζ z y))) x₀ y₀ := by
  refine SurfScAt.prodMk ?_ hζ
  refine hw.smooth hN hx₀ (P := ℝ) (θ := fun _ => 0) (isScSmooth_const_val (isScDomain_open hN) (0 : ℝ))
    (Φ := fun v : (ℝ × S.S) × Q => ψ v.2) ?_
  have t : Tendsto (fun v : (ℝ × S.S) × Q => v.2) (𝓝 (((0 : ℝ), y₀), w x₀ y₀)) (𝓝 (w x₀ y₀)) :=
    continuousAt_snd
  filter_upwards [t.eventually (ψ.open_source.mem_nhds hs)] with v hv
  exact ContMDiffAt.comp v (contMDiffAt_of_mem_maximalAtlas hψ hv) contMDiffAt_snd

include hk2 hk3 hw hψ hs hζ hN hx₀ in
/-- **The forms `Γ(w, ζ) ∘ Ξ`** for a smooth family `Γ(x) : T_{f(x)}Q → T_{g(x)}Q` of linear maps, `x` in an open
set `O` of `TQ`. -/
theorem SurfFormAt.tangent {O : Set (TangentBundle 𝓘(ℝ, E) Q)} (hOo : IsOpen O)
    (hO : (⟨w x₀ y₀, ζ x₀ y₀⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ O) {f g : TangentBundle 𝓘(ℝ, E) Q → Q}
    {Γ : TangentBundle 𝓘(ℝ, E) Q → E →L[ℝ] E} (hf : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ f x)
    (hg : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞ g x)
    (hΓ : ∀ x ∈ O, ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E →L[ℝ] E) ∞ (inTC f g Γ x) x)
    (hF : SurfFormAt k δ h0 hmono (fun z y => f ⟨w z y, ζ z y⟩) Ξ x₀ y₀) :
    SurfFormAt k δ h0 hmono (fun z y => g ⟨w z y, ζ z y⟩)
      (fun z y => (Γ ⟨w z y, ζ z y⟩).comp (Ξ z y)) x₀ y₀ := by
  set T := tangentChart ψ hψ with hTd
  have hT : ∀ z y, w z y ∈ ψ.source → T.symm (ψ (w z y), rd ψ (w z y) (ζ z y)) =
      (⟨w z y, ζ z y⟩ : TangentBundle 𝓘(ℝ, E) Q) := fun z y hy =>
    T.left_inv (x := (⟨w z y, ζ z y⟩ : TangentBundle 𝓘(ℝ, E) Q)) hy
  have hb := surfScAt_tangent hw hψ hs hζ hN hx₀
  have hsm : ∀ᶠ n in 𝓝 (((0 : ℝ), y₀), (ψ (w x₀ y₀), rd ψ (w x₀ y₀) (ζ x₀ y₀))),
      ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E).tangent ∞
        (fun n : (ℝ × S.S) × (E × E) => T.symm n.2) n ∧ T.symm n.2 ∈ O := by
    have t : Tendsto (fun n : (ℝ × S.S) × (E × E) => n.2) (𝓝 (((0 : ℝ), y₀),
      (ψ (w x₀ y₀), rd ψ (w x₀ y₀) (ζ x₀ y₀)))) (𝓝 (ψ (w x₀ y₀), rd ψ (w x₀ y₀) (ζ x₀ y₀))) := continuousAt_snd
    have h1 : (ψ (w x₀ y₀), rd ψ (w x₀ y₀) (ζ x₀ y₀)) ∈ T.target := ⟨ψ.map_source hs, mem_univ _⟩
    have h2 := (T.continuousAt_symm h1).preimage_mem_nhds (hOo.mem_nhds (by rw [hT _ _ hs]; exact hO))
    filter_upwards [t.eventually (T.open_target.mem_nhds h1), t.eventually h2] with n h3 h4
    exact ⟨ContMDiffAt.comp (I' := 𝓘(ℝ, E × E)) n
      ((contMDiffOn_tangentChart_symm hψ).contMDiffAt (T.open_target.mem_nhds h3)) contMDiffAt_snd, h4⟩
  have hnear := hw.1.eventually (ψ.open_source.mem_nhds hs)
  have s1 : ∀ᶠ n in 𝓝 (((0 : ℝ), y₀), (ψ (w x₀ y₀), rd ψ (w x₀ y₀) (ζ x₀ y₀))),
      ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E) ∞
        (fun n : (ℝ × S.S) × (E × E) => f (T.symm n.2)) n :=
    hsm.mono fun n hn => ContMDiffAt.comp n (hf _ hn.2) hn.1
  have s2 : ∀ᶠ n in 𝓝 (((0 : ℝ), y₀), (ψ (w x₀ y₀), rd ψ (w x₀ y₀) (ζ x₀ y₀))),
      ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E) ∞
        (fun n : (ℝ × S.S) × (E × E) => g (T.symm n.2)) n :=
    hsm.mono fun n hn => ContMDiffAt.comp n (hg _ hn.2) hn.1
  have s3 : ∀ᶠ n in 𝓝 (((0 : ℝ), y₀), (ψ (w x₀ y₀), rd ψ (w x₀ y₀) (ζ x₀ y₀))),
      ContMDiffAt ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, E2)).prod 𝓘(ℝ, E × E)) 𝓘(ℝ, E →L[ℝ] E) ∞
        (inTC (fun n : (ℝ × S.S) × (E × E) => f (T.symm n.2)) (fun n => g (T.symm n.2))
          (fun n => Γ (T.symm n.2)) n) n :=
    hsm.mono fun n hn => contMDiffAt_inTC_comp (hΓ _ hn.2) hn.1
  have s4 : ∀ᶠ y : X 0 × S.S in 𝓝 (x₀, y₀), f ⟨w y.1 y.2, ζ y.1 y.2⟩ =
      f (T.symm (ψ (w y.1 y.2), rd ψ (w y.1 y.2) (ζ y.1 y.2))) :=
    hnear.mono fun v hv => congrArg f (hT _ _ hv).symm
  have hθ : IsScSmooth (F := ScBanach.const ℝ) N fun _ => (0 : ℝ) :=
    isScSmooth_const_val (isScDomain_open hN) (0 : ℝ)
  have k1 := SurfFormAt.push hk2 hk3 hF hb hN hx₀ hθ (f := fun n => f (T.symm n.2))
    (g := fun n => g (T.symm n.2)) (T := fun n => Γ (T.symm n.2)) s1 s2 s3 s4
  exact k1.congr (hnear.mono fun v hv => ⟨congrArg g (hT _ _ hv),
    congrArg (fun x => (Γ x).comp (Ξ v.1 v.2)) (hT _ _ hv)⟩)

include hk2 hk3 hw hψ hs hζ hN hx₀ in
/-- **The forms `Γ[exp_w(ζ), w] ∘ Ξ`** along `exp_w(ζ)`. -/
theorem SurfFormAt.transport (hO : (⟨w x₀ y₀, ζ x₀ y₀⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ L.O)
    (hF : SurfFormAt k δ h0 hmono w Ξ x₀ y₀) :
    SurfFormAt k δ h0 hmono (fun z y => L.ex ⟨w z y, ζ z y⟩)
      (fun z y => (transportMap J L ⟨w z y, ζ z y⟩).comp (Ξ z y)) x₀ y₀ :=
  SurfFormAt.tangent hk2 hk3 hw hψ hs hζ hN hx₀ L.isOpen hO (f := fun x => x.proj) (g := L.ex)
    (Γ := transportMap J L) (fun _ _ => contMDiff_proj.contMDiffAt)
    (fun _ hx => contMDiffAt_ex_of_mem L hx) (fun _ hx => contMDiffAt_transport L J hx) hF

include hk2 hk3 hw hψ hs hζ hN hx₀ in
/-- **The forms `Γ[exp_w(ζ), w]⁻¹ ∘ Ξ`** along `w`, for forms `Ξ` along `exp_w(ζ)`. -/
theorem SurfFormAt.transport_inverse
    (hO : (⟨w x₀ y₀, ζ x₀ y₀⟩ : TangentBundle 𝓘(ℝ, E) Q) ∈ transportUnits L J)
    (hF : SurfFormAt k δ h0 hmono (fun z y => L.ex ⟨w z y, ζ z y⟩) Ξ x₀ y₀) :
    SurfFormAt k δ h0 hmono w
      (fun z y => (transportInv J L ⟨w z y, ζ z y⟩).comp (Ξ z y)) x₀ y₀ :=
  SurfFormAt.tangent hk2 hk3 hw hψ hs hζ hN hx₀ (isOpen_transportUnits L J) hO (f := L.ex)
    (g := fun x => x.proj) (Γ := transportInv J L) (fun _ hx => contMDiffAt_ex_of_mem L hx.1)
    (fun _ _ => contMDiff_proj.contMDiffAt) (fun _ hx => contMDiffAt_transport_inverse L J hx) hF

end Transport

end GWMemoir.General

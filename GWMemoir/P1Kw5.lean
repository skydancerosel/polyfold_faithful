import GWMemoir.P1Kw1
import GWMemoir.P1Hn4

/-!
# Multiplication of the forms over the glued sphere by a smooth function of a section

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, formula (3.9), §2.4 and §4.4.

Away from the nodes the change of the fibre coordinate between the memoir's bundle chart and the
bundle family of `W` is the multiplication by complex linear maps `K(z)` which are smooth functions of
`z` and of the value at `z` of a section.  For a fixed gluing parameter `c ≠ 0` this is a family of
fibre maps on the pairs of forms over the two spheres.

* **`p1kw_mulFar`**: multiplication by `m(y, ex(y, ξ(y)))` for sections `ξ` near a given one;
* **`p1kw_far`**: the maps `F ↦ B_{c, x₂}(K ∘ H_{c, x₁} F)`, as families of fibre maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

/-! ## 1. Multiplication on the sphere -/

section Mul

variable {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

local notation "FS" => s2FibSc jStd hAs δs h0s hmonos
local notation "CX" => p1buCX As 1 δs h0s hmonos
local notation "repS" => IsRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)
local notation "repF" => IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos)

/-- **Multiplication by a smooth function of a section** near `ξ₀`, on the forms along the identity
of the sphere: `(M ϖ)(y) = M(y) ∘ ϖ(y)`, where `M(y)` is given in `ℝ³` by `m(y, ex(y, ξ(y)))`. -/
theorem p1kw_mulFar {ξ : (parDom V W) 0 → Section E2 sphere3} {G : Set ((parDom V W) 0)}
    (hG : IsOpen G) {u₀ : (parDom V W) 0} (hu₀ : u₀ ∈ G) {m' : (parDom V W) 0 → (CX) 0}
    (hm' : IsScSmooth (E := parDom V W) (F := CX) G m')
    (hl : ∀ u, ((m' u).1 : Fin 1 → ℝ) = fun _ => 1)
    (hc : ∀ u ∈ G, IsContSection ncMU (ξ u) ∧ repS (ξ u) (m' u).2)
    {m : S2 × S2 → E3 →L[ℝ] E3} {N : Set (S2 × S2)} (hN : IsOpen N)
    (h0 : ∀ y : S2, (y, ncM_localAddition.ex ⟨ncMU y, ξ u₀ y⟩) ∈ N)
    (hm : ContMDiffOn (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ m N) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧
      ∃ T : (parDom V W) 0 → (FS) 0 →L[ℝ] (FS) 0, P1BvFib G' T ∧
      ∀ u ∈ G', ∀ (M : S2 → E2 →L[ℝ] E2), (∀ (y : S2) (x : E2),
          m (y, ncM_localAddition.ex ⟨ncMU y, ξ u y⟩) (incD (ncMU y) x) = incD (ncMU y) (M y x)) →
        ∀ ϖ : Form E2 sphere3, IsAntiOff jStd sphere3 ncMU (p1bvMl M ϖ) →
          ∀ w : (FS) 0, repF ϖ w.1 → repF (p1bvMl M ϖ) (T u w).1 := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  let l₀ : Fin 1 → ℝ := fun _ => 1
  have hl₀ : l₀ ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  let W' : Fin As.nd → P1BvArg 1 → S2 × S2 := fun i q =>
    (p1ollY (As.center i) (As.ε i) q, p1hsE ncMU (As.center i) (As.ε i) q)
  have hW : ∀ i, ∀ q ∈ p1hsEO ncMU 1 (As.center i) (As.ε i),
      ContMDiffAt 𝓘(ℝ, P1BvArg 1) (𝐈.prod 𝐈) ∞ (W' i) q := fun i q hq => by
    have h1 : ContMDiffAt 𝓘(ℝ, P1BvArg 1) 𝐈 ∞ (p1ollY (d := 1) (As.center i) (As.ε i)) q :=
      p1ollY_smooth _ _ q
    exact h1.prodMk (p1hsE_smooth contMDiff_ncMU hq)
  let Ω : Fin As.nd → Set (P1BvArg 1) := fun i =>
    p1hsEO ncMU 1 (As.center i) (As.ε i) ∩ W' i ⁻¹' N
  have hΩ : ∀ i, IsOpen (Ω i) := fun i =>
    ContinuousOn.isOpen_inter_preimage
      (fun q hq => (hW i q hq).continuousAt.continuousWithinAt)
      (p1hsEO_isOpen contMDiff_ncMU _ _) hN
  have hWpt : ∀ (ζ : Section E2 sphere3) (i) (p) (_ : p ∈ closedDisc),
      W' i (p, l₀, p1hsRd As ζ i p) = (p1bt9y (As.center i) (As.ε i) p,
        ncM_localAddition.ex ⟨ncMU (p1bt9y (As.center i) (As.ε i) p),
          ζ (p1bt9y (As.center i) (As.ε i) p)⟩) :=
    fun ζ i p hp => Prod.ext rfl (p1hsE_pt hAs ζ l₀ i hp)
  have hK : ∀ i, ∀ p ∈ closedDisc, (p, l₀, p1hsRd As (ξ u₀) i p) ∈ Ω i := fun i p hp => by
    refine ⟨S2DegLin.place_mem_s2UDom hAs i (closedDisc_sub_KP hp), ?_⟩
    change W' i _ ∈ N
    rw [hWpt _ i p hp]
    exact h0 _
  obtain ⟨k, e, he, H⟩ := p1hs_exists_coef contMDiff_ncMU hAs (hc u₀ hu₀).1 hl₀
    (f := fun i q => m (W' i q)) hΩ
    (fun i q hq => ((hm.contMDiffAt (hN.mem_nhds hq.2)).comp q
      (hW i q hq.1)).contDiffAt.contDiffWithinAt) hK
  have hF : FormsDense jStd As δs h0s hmonos := ncM_formsDense δs h0s hmonos jStd As hAs
  obtain ⟨P, hP⟩ := p1bu1_exists_fibProj (X := sphere3) rfl sphere3_chartsOnto contMDiff_ncMU jStd
    As hAs δs h0s hmonos hF
  obtain ⟨I, hI⟩ := p1oll_inc_op contMDiff_ncMU As hAs δs h0s hmonos As δs h0s hmonos
  obtain ⟨R, hR⟩ := p1oll_ret_op contMDiff_ncMU As hAs δs h0s hmonos As δs h0s hmonos
  have hKp : 0 < S2DegLin.s2SupK contMDiff_ncMU As hAs + 1 := by
    have := S2DegLin.s2SupK_nonneg contMDiff_ncMU As hAs; linarith
  have hcm' : ContinuousOn m' G := hm'.isSc1.isSc0.continuousOn_base
  set G' : Set ((parDom V W) 0) := G ∩ m' ⁻¹'
    {q : (CX) 0 | ‖q.2 - (m' u₀).2‖ * (S2DegLin.s2SupK contMDiff_ncMU As hAs + 1) < e} with hG'
  have hG'o : IsOpen G' := hcm'.isOpen_inter_preimage hG
    (isOpen_lt (((continuous_snd.sub continuous_const).norm).mul continuous_const) continuous_const)
  have hd' : IsScDomain (parDom V W) G' := (relOpen_of_isOpen hG'o).isScDomain
  refine ⟨G', hG'o, ⟨hu₀, ?_⟩, inter_subset_left,
    fun v => (P 0).comp ((R 0).comp
      ((p1hsC_clm k contMDiff_ncMU hAs GS δs h0s hmonos (m' v)).comp
        ((I 0).comp (p1ncbIncl hF 0)))), ?_, ?_⟩
  · change ‖(m' u₀).2 - (m' u₀).2‖ * _ < e
    rw [sub_self, norm_zero, zero_mul]; exact he
  · exact P1BvFib.comp hG'o (P1BvFib.op hG'o P) (P1BvFib.comp hG'o (P1BvFib.op hG'o R)
      (P1BvFib.comp hG'o (p1hsFib_coef hG'o (hm'.of_subset hd' inter_subset_left))
        (P1BvFib.comp hG'o (P1BvFib.op hG'o I) (P1BvFib.op hG'o (p1ncbIncl hF)))))
  intro v hv M hM ϖ hanti w hw
  obtain ⟨c1, c2⟩ := hc v hv.1
  have hcf := fun i p (hp : p ∈ closedDisc) => H i p hp l₀ _ (by rw [sub_self, norm_zero]; exact he)
    (p1hs_near (hu := contMDiff_ncMU) (hA := hAs) c1 (hc u₀ hu₀).1 c2 (hc u₀ hu₀).2 hv.2 i hp)
  have f1 := hI _ _ hw
  have f2 := p1hs_coef_rep (hu := contMDiff_ncMU) (hA := hAs) (G := GS) c2 l₀
    (L := fun y : S2 => m (y, ncM_localAddition.ex ⟨ncMU y, ξ v y⟩)) (fun i p hp a b => by
      rw [(hcf i p hp).2 a b, hWpt _ i p hp]) f1
  have em : m' v = ((l₀, (m' v).2) : (CX) 0) := Prod.ext (hl v) rfl
  have f3 := hR _ _ f2
  have e : p1bvMl (fun y => retrD (ncMU y)) (p1bvMl (fun y : S2 =>
        m (y, ncM_localAddition.ex ⟨ncMU y, ξ v y⟩))
        (p1bvMl (fun y => incD (ncMU y)) ϖ)) = p1bvMl M ϖ := by
    refine funext fun y : S2 => ContinuousLinearMap.ext fun x => ?_
    change retrD (ncMU y) (m (y, _) (incD (ncMU y) (ϖ y x))) = M y (ϖ y x)
    rw [hM, retrD_incD]
  replace f3 := (congrArg (fun r => repF r _) e).mp f3
  have hmem := formsSub_le jStd As δs h0s hmonos ⟨_, hanti, f3⟩
  have f4 := (congrArg (fun r => repF (p1bvMl M ϖ) r) (congrArg Subtype.val (hP _ hmem))).mpr f3
  exact (congrArg (fun q : (CX) 0 => repF (p1bvMl M ϖ) (P 0 (R 0
    (p1hsC_clm k contMDiff_ncMU hAs GS δs h0s hmonos q (I 0 (p1ncbIncl hF 0 w))))).1) em).mpr f4

end Mul

/-! ## 2. The far part for a fixed gluing parameter -/

section Far

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

local notation "EA" => p1NEuSc hA C.δ C.h0 C.hmono hD
local notation "ηA" => p1NEta hA C.δ C.h0 C.hmono hD
local notation "SS" => (parDom V W) 0
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

/-- The transport `Γ(y, ex(y, ξ_c(y)))` of the coordinates of the glued forms. -/
abbrev p1kwG0 (c : ℂ) (η : Section E2 twoSpheres) (y : S2) : E2 →L[ℝ] E2 :=
  ncM_localAddition.transport jStd (ncMU y) (p1bxXi c η y)

include hG hs1 hAs in
/-- **The far part**: for a fixed parameter `c` and sc-smooth sections `x₁`, `x₂`, `x₃` the maps
`F ↦ B_{c, x₂}(K ∘ H_{c, x₁} F)` form a family of fibre maps, if `Γ₂⁻¹ K Γ₁` is given in `ℝ³` by a
smooth function `m` of `y` and of the value `G_c(x₃)(y)`. -/
theorem p1kw_far (h1 : ∀ o, C.A.s0 o = 1) {s₀ : SS} {G : Set SS}
    (hGo : IsOpen G) (hs₀ : s₀ ∈ G) {x₁ x₂ x₃ : SS → (EA) 0}
    (hx₁ : IsScSmooth (E := parDom V W) (F := EA) G x₁)
    (hx₂ : IsScSmooth (E := parDom V W) (F := EA) G x₂)
    (hx₃ : IsScSmooth (E := parDom V W) (F := EA) G x₃) {r : ℝ}
    (hr₁ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₁ s₀) r)
    (hr₂ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₂ s₀) r)
    (hr₃ : P1bwtRad hA C.δ C.h0 C.hmono hD As (x₃ s₀) r)
    {c : ℂ} (hc : c ∈ t4kΛ) (hcr : ‖c‖ < r) (hcC : ‖c‖ < ntSpA1 C)
    {m : S2 × S2 → E3 →L[ℝ] E3} {N : Set (S2 × S2)} (hN : IsOpen N)
    (h0 : ∀ y : S2, (y, p1bu1G c (ηA (x₃ s₀)) y) ∈ N)
    (hm : ContMDiffOn (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ m N) :
    ∃ G' : Set SS, IsOpen G' ∧ s₀ ∈ G' ∧ G' ⊆ G ∧
      ∃ T : SS → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib (V := V) (W := W) G' T ∧
        ∀ s ∈ G', ∀ K : S2 → E2 →L[ℝ] E2,
          (∀ (y : S2) (v : E2), m (y, p1bu1G c (ηA (x₃ s)) y) (incD y v) = incD y
            (Ring.inverse (p1kwG0 c (ηA (x₂ s)) y) (K y (p1kwG0 c (ηA (x₁ s)) y v)))) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 →
            (∀ y : S2, (K y).comp ((p1bu1TrN hc (ηA (x₁ s)) (p1bu1_hU _)).H F y) ∈
              sphere3.antiLinearForms jStd (p1bu1G c (ηA (x₂ s)) y) y) →
            repC ((p1bu1TrN hc (ηA (x₂ s)) (p1bu1_hU _)).B
              (p1bvMl K ((p1bu1TrN hc (ηA (x₁ s)) (p1bu1_hU _)).H F)) : Form E2 sphTree2.X)
              (T s w).1 := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨μ, hμ⟩ := p1bwt_exists_m hAs C.δ C.h0 C.hmono hA C.δ C.h0 C.hmono hD hG hs1 hc
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hGo).isScDomain
  have hzero : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G (fun _ => (0 : ℂ)) :=
    (ncMap_isScSmooth_of (fun m _ => ⟨(0 : ℂ), by rw [ScBanach.const_toBase]⟩)
      fun m => contDiff_const).of_subset hGd (subset_univ _)
  set f₁ : SS → (parDom ℂ EA) 0 := fun s => ((0 : ℂ), x₁ s) with hf₁
  set f₂ : SS → (parDom ℂ EA) 0 := fun s => ((0 : ℂ), x₂ s) with hf₂
  set f₃ : SS → (parDom ℂ EA) 0 := fun s => ((0 : ℂ), x₃ s) with hf₃
  have hs₁ : IsScSmooth (E := parDom V W) (F := parDom ℂ EA) G f₁ := hzero.scPair hGd hx₁
  have hs₂ : IsScSmooth (E := parDom V W) (F := parDom ℂ EA) G f₂ := hzero.scPair hGd hx₂
  have hs₃ : IsScSmooth (E := parDom V W) (F := parDom ℂ EA) G f₃ := hzero.scPair hGd hx₃
  have ev : ∀ {x : SS → (EA) 0}, IsScSmooth (E := parDom V W) (F := EA) G x →
      P1bwtRad hA C.δ C.h0 C.hmono hD As (x s₀) r → ∀ᶠ s in 𝓝 s₀,
        (∀ y : S2, 2 * (1 / 4) ≤ inner ℝ ((y : S2) : E3) ((p1bu1G c (ηA (x s)) y : S2) : E3)) ∧
        P1BvtBase c p1bxIdD (ηA (x s)) p1bxId (p1bxXi c (ηA (x s))) := fun {x} hx hr => by
    filter_upwards [(hx.isSc1.isSc0.continuousOn_base.continuousAt (hGo.mem_nhds hs₀)).eventually
      (hr c hc.1 hcr)] with s h using ⟨h.1, h.2.1⟩
  have ev₀ : ∀ᶠ s in 𝓝 s₀, s ∈ G := hGo.mem_nhds hs₀
  obtain ⟨G₀, hG₀s, hG₀o, hs₀'⟩ := _root_.mem_nhds_iff.1
    (ev₀.and ((ev hx₁ hr₁).and ((ev hx₂ hr₂).and (ev hx₃ hr₃))))
  have hG₀G : G₀ ⊆ G := fun s hs => (hG₀s hs).1
  have hd₀ : IsScDomain (parDom V W) G₀ := (relOpen_of_isOpen hG₀o).isScDomain
  have hex : ∀ s ∈ G₀, ∀ y : S2, ncM_localAddition.ex ⟨ncMU y, p1bxXi c (ηA (x₃ s)) y⟩ =
      p1bu1G c (ηA (x₃ s)) y := fun s hs y => p1bx8_base_ex (hG₀s hs).2.2.2.2 y
  obtain ⟨G₁, hG₁, hu₁, hs₁', R, hR, HR⟩ := p1kw_mulFar hAs C.δ C.h0 C.hmono hG₀o hs₀'
    (ξ := fun s => p1bxXi c (ηA (x₃ s))) (m' := fun s => μ (f₃ s))
    (IsScSmooth.comp hd₀ (isScDomain_univ _) hμ.1 (hs₃.of_subset hd₀ hG₀G) (mapsTo_univ _ _))
    (fun s => (hμ.2 (f₃ s)).1) (fun s hs => (hμ.2 (f₃ s)).2 (hG₀s hs).2.2.2.1) hN
    (fun y => by rw [hex s₀ hs₀' y]; exact h0 y) hm
  obtain ⟨G₂, hG₂, hu₂, NA, _, hNA, _, HA⟩ := p1bwt_local C hAs C.δ C.h0 C.hmono hA C.δ C.h0 C.hmono
    hD GS h1 hr₁ hc.1 hcr hcC hμ 0
  obtain ⟨G₃, hG₃, hu₃, _, NB, _, hNB, HB⟩ := p1bwt_local C hAs C.δ C.h0 C.hmono hA C.δ C.h0 C.hmono
    hD GS h1 hr₂ hc.1 hcr hcC hμ 0
  have hfc₁ : ContinuousOn f₁ G := hs₁.isSc1.isSc0.continuousOn_base
  have hfc₂ : ContinuousOn f₂ G := hs₂.isSc1.isSc0.continuousOn_base
  set G' : Set SS := G₁ ∩ ((G₀ ∩ f₁ ⁻¹' G₂) ∩ (G₀ ∩ f₂ ⁻¹' G₃)) with hG'
  have hG'o : IsOpen G' := hG₁.inter (((hfc₁.mono hG₀G).isOpen_inter_preimage hG₀o hG₂).inter
    ((hfc₂.mono hG₀G).isOpen_inter_preimage hG₀o hG₃))
  have hd' : IsScDomain (parDom V W) G' := (relOpen_of_isOpen hG'o).isScDomain
  have hG'G : G' ⊆ G := fun s hs => hG₀G hs.2.1.1
  refine ⟨G', hG'o, ⟨hu₁, ⟨hs₀', hu₂⟩, hs₀', hu₃⟩, hG'G,
    fun s => (NB (f₂ s)).comp ((R s).comp (NA (f₁ s))),
    (p1by_fib_pre hG'o hG₃ (hs₂.of_subset hd' hG'G) (fun s hs => hs.2.2.2) hNB).comp hG'o
      ((hR.mono hG'o fun s hs => hs.1).comp hG'o
        (p1by_fib_pre hG'o hG₂ (hs₁.of_subset hd' hG'G) (fun s hs => hs.2.1.2) hNA)),
    fun s hs K hK F w hF hw hKa => ?_⟩
  have hs0 := hs.2.1.1
  have H₁ := (hG₀s hs0).2.1.2
  have H₂ := (hG₀s hs0).2.2.1.2
  have f1 := (HA (f₁ s) hs.2.1.2 H₁).1 F w hF hw
  have iv : ∀ (y : S2) (v : E2), p1kwG0 c (ηA (x₁ s)) y (Ring.inverse (p1kwG0 c (ηA (x₁ s)) y) v) = v :=
    fun y v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (Ring.mul_inverse_cancel _ (H₁.hS y))
  have iv₂ : ∀ (y : S2) (v : E2),
      p1kwG0 c (ηA (x₂ s)) y (Ring.inverse (p1kwG0 c (ηA (x₂ s)) y) v) = v :=
    fun y v => congrArg (fun T : E2 →L[ℝ] E2 => T v) (Ring.mul_inverse_cancel _ (H₂.hS y))
  let M : S2 → E2 →L[ℝ] E2 := fun y => (Ring.inverse (p1kwG0 c (ηA (x₂ s)) y)).comp
    ((K y).comp (p1kwG0 c (ηA (x₁ s)) y))
  have hval : ∀ (y : S2) (v : E2), p1bvMl M (p1bvtNA H₁ F) y v =
      Ring.inverse (p1kwG0 c (ηA (x₂ s)) y)
        (K y ((p1bu1TrN hc (ηA (x₁ s)) (p1bu1_hU _)).H F y v)) := fun y v => by
    change Ring.inverse (p1kwG0 c (ηA (x₂ s)) y) (K y (p1kwG0 c (ηA (x₁ s)) y (p1bvtNA H₁ F y v))) = _
    rw [p1bx8_NA H₁ F y v, iv]
  have hanti : IsAntiOff jStd sphere3 ncMU (p1bvMl M (p1bvtNA H₁ F)) := fun y _ => by
    have hy := (NodalSurface.mem_antiLinearForms _ _).1 (hKa y)
    refine (NodalSurface.mem_antiLinearForms _ _).2 fun v => ?_
    refine (congrArg _ (hval y v)).trans (Eq.trans ?_ (congrArg Neg.neg (hval y _)).symm)
    set Γ : E2 →L[ℝ] E2 := p1kwG0 c (ηA (x₂ s)) y with hΓ
    have k4 : ∀ w : E2, Ring.inverse Γ (Γ w) = w := fun w =>
      congrArg (fun T : E2 →L[ℝ] E2 => T w) (Ring.inverse_mul_cancel _ (H₂.hS y))
    have k1 := hy v
    have k2 := congrArg (fun T : E2 →L[ℝ] E2 => T (Ring.inverse Γ
      (K y ((p1bu1TrN hc (ηA (x₁ s)) (p1bu1_hU _)).H F y v))))
      (ncM_localAddition.transport_comp_J jStd (ncMU y) (p1bxXi c (ηA (x₂ s)) y))
    have k3 : Γ (jStd.J (ncMU y) (Ring.inverse Γ
        (K y ((p1bu1TrN hc (ηA (x₁ s)) (p1bu1_hU _)).H F y v)))) =
        jStd.J (ncM_localAddition.ex ⟨ncMU y, p1bxXi c (ηA (x₂ s)) y⟩) (Γ (Ring.inverse Γ
          (K y ((p1bu1TrN hc (ηA (x₁ s)) (p1bu1_hU _)).H F y v)))) := k2
    have k0 : ∀ w : E2, Γ (Ring.inverse Γ w) = w := fun w => iv₂ y w
    rw [k0, p1bx8_base_ex H₂ y] at k3
    have k5 := congrArg (fun w : E2 => (Ring.inverse Γ : E2 →L[ℝ] E2) w) (k3.trans k1)
    exact ((k4 _).symm.trans k5).trans (map_neg (Ring.inverse Γ : E2 →L[ℝ] E2) _)
  have f2 := HR s hs.1 M (fun y v => by rw [hex s hs0 y]; exact hK y v) _ hanti _ f1
  have f3 := (HB (f₂ s) hs.2.2.2 H₂).2 _ _ hanti f2
  rw [p1bx8_NB H₂] at f3
  have e : p1bu1Mz (fun y => ncM_localAddition.transport jStd (ncMU y) (p1bxXi c (ηA (x₂ s)) y))
      (p1bvMl M (p1bvtNA H₁ F)) =
      p1bvMl K ((p1bu1TrN hc (ηA (x₁ s)) (p1bu1_hU _)).H F) := by
    refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
    exact (congrArg (p1kwG0 c (ηA (x₂ s)) y) (hval y v)).trans (iv₂ y _)
  rw [e] at f3
  exact f3

end Far

end GWMemoir

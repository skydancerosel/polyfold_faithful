import GWMemoir.P1BunX21

/-!
# The far parts and the neck part over a general parameter space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52, and Theorem 2.55, pp. 57–60), Theorem 5.1 (pp. 135–147) and Lemma 3.17 (pp. 72–74).

For a map with two nodes the fibre maps are built at one node at a time, with the other gluing
parameter and the other sections among the parameters.  The far part (`GWMemoir.P1BunX8`) and the
neck part (`GWMemoir.P1BunX15`) are therefore needed over a general space `V ⊕ W` of parameters
which carries the gluing parameter and the sections of the node as sc-smooth functions.

* **`p1buc1_exists_far0`**, `p1buc1_exists_far`: the far part;
* **`p1buc1_exists_neck`**: the neck part.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck GWMemoir.Comp51 MeasureTheory

noncomputable section

namespace GWMemoir

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. The far part -/

/-- Constant maps into a finite-dimensional space. -/
theorem p1buc_const_isScSmooth {E : ScBanach} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {G : Set (E 0)} (hG : IsScDomain E G) (c : Y) :
    IsScSmooth (E := E) (F := ScBanach.const Y) G fun _ => c := by
  have hs : c ∈ (ScBanach.const Y).smooth :=
    (ScBanach.const Y).mem_smooth_iff.2 fun m => ⟨c, by rw [ScBanach.const_toBase]⟩
  refine IsScSmooth.of_contDiffOn_levels hG
    (fun m _ _ => (ScBanach.const Y).mem_smooth_iff.1 hs m) fun m => ?_
  obtain ⟨y, hy⟩ := (ScBanach.const Y).mem_smooth_iff.1 hs m
  exact contDiffOn_const.congr fun z _ => levelMap_eq_of_toBase_eq hy

section Far

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD
local notation "QQ" => (parDom V W) 0
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

include hG hs1 hAs in
/-- **The far part as a family of fibre maps** near `u₀`: the sections of the source
and of the target are the second components of `f` and `f'`, `κ` is the parameter of the diffeomorphisms. -/
theorem p1buc1_exists_far0 (h1 : ∀ o, C.A.s0 o = 1) {r : ℝ} (hr : P1bx6Rad hA δ h0 hmono hD As r)
    {a : ℂ} (ha : a ∈ t4kΛ) (har : ‖a‖ < r) (haC : ‖a‖ < ntSpA1 C) {u₀ : QQ}
    {G : Set QQ} (hGo : IsOpen G) (hu₀ : u₀ ∈ G) {f f' : QQ → (parDom ℂ EU) 0}
    (hf : IsScSmooth (E := parDom V W) (F := parDom ℂ EU) G f)
    (hf' : IsScSmooth (E := parDom V W) (F := parDom ℂ EU) G f')
    (hx₀ : ‖(f u₀).2‖ < r) (hx₀' : ‖(f' u₀).2‖ < r)
    (g : HolAutS2) {Ω : S2 → ℝ} (hΩ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ Ω)
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD' : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    (hhol : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y).comp (jStdMap y) =
      (jStdMap (D κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y))
    {κ : QQ → Pa} (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ u₀ ∈ Λ) :
    ∃ G' : Set QQ, IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib (V := V) (W := W) G' T ∧
        ∀ u ∈ G', (∀ y, Ω y ≠ 0 →
            g.φ (p1bu1G a (ηe (f u).2) (D (κ u) y)) = p1bu1G a (ηe (f' u).2) y) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 →
            repC ((p1bu1TrN ha (ηe (f' u).2) (p1bu1_hU _)).B
              (p1bx8G ha (ηe (f u).2) g Ω (D (κ u)) F) : Form E2 sphTree2.X) (T u w).1 := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨m, hm⟩ := p1bx6_exists_m hAs C.δ C.h0 C.hmono hA δ h0 hmono hD hG hs1 hr ha.1 har ha
  have hG0 : IsScDomain (parDom V W) G := (relOpen_of_isOpen hGo).isScDomain
  have hcf : ContinuousOn f G := hf.isSc1.isSc0.continuousOn_base
  have hcf' : ContinuousOn f' G := hf'.isSc1.isSc0.continuousOn_base
  have hb : IsOpen {v : (parDom ℂ EU) 0 | ‖v.2‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  set G₀ : Set QQ := (G ∩ f' ⁻¹' {v | ‖v.2‖ < r}) ∩ (G ∩ f ⁻¹' {v | ‖v.2‖ < r}) with hG₀
  have hG₀o : IsOpen G₀ := (hcf'.isOpen_inter_preimage hGo hb).inter
    (hcf.isOpen_inter_preimage hGo hb)
  have hG₀G : G₀ ⊆ G := fun u hu => hu.1.1
  have hd₀ : IsScDomain (parDom V W) G₀ := (relOpen_of_isOpen hG₀o).isScDomain
  have hf₀ := hf.of_subset hd₀ hG₀G
  have hf₀' := hf'.of_subset hd₀ hG₀G
  have hu₀' : u₀ ∈ G₀ := ⟨⟨hu₀, hx₀'⟩, hu₀, hx₀⟩
  obtain ⟨G₁, hG₁, hu₁, hs₁, hκ₁, R, hR, HR⟩ := p1bx7_exists_far hAs C.δ C.h0 C.hmono GS hG₀o
    hu₀' (IsScSmooth.comp hd₀ (isScDomain_univ _) hm.1 hf₀ (mapsTo_univ _ _))
    (IsScSmooth.comp hd₀ (isScDomain_univ _) hm.1 hf₀' (mapsTo_univ _ _))
    (ξ := fun u => p1bxXi a (ηe (f u).2)) (ξ' := fun u => p1bxXi a (ηe (f' u).2))
    (fun u => (hm.2 (f u)).1) (fun u => (hm.2 (f' u)).1) (fun u hu => (hm.2 (f u)).2 hu.2.2)
    (fun u hu => (hm.2 (f' u)).2 hu.1.2) (hr a ha.1 har _ hx₀).2.2 (hr a ha.1 har _ hx₀').2.2
    g hΩ hΛ hNf hD' (hκ.of_subset hd₀ hG₀G) hκ₀
  obtain ⟨G₂, hG₂, hu₂, hs₂, NA, _, hNA, _, HA⟩ := p1bx6_local C hAs C.δ C.h0 C.hmono hA δ h0 hmono hD
    GS h1 hr ha.1 har haC hm (u₀ := f u₀) hx₀
  obtain ⟨G₃, hG₃, hu₃, hs₃, _, NB, _, hNB, HB⟩ := p1bx6_local C hAs C.δ C.h0 C.hmono hA δ h0 hmono hD
    GS h1 hr ha.1 har haC hm (u₀ := f' u₀) hx₀'
  set G' : Set QQ := G₁ ∩ ((G₀ ∩ f ⁻¹' G₂) ∩ (G₀ ∩ f' ⁻¹' G₃)) with hG'
  have hG'o : IsOpen G' := hG₁.inter
    (((hcf.mono hG₀G).isOpen_inter_preimage hG₀o hG₂).inter
      ((hcf'.mono hG₀G).isOpen_inter_preimage hG₀o hG₃))
  have hd' : IsScDomain (parDom V W) G' := (relOpen_of_isOpen hG'o).isScDomain
  have hNA' : P1BvFib (V := V) (W := W) G' fun u => NA (f u) :=
    p1by_fib_pre hG'o hG₂ (hf₀.of_subset hd' fun u hu => hu.2.1.1) (fun u hu => hu.2.1.2) hNA
  have hNB' : P1BvFib (V := V) (W := W) G' fun u => NB (f' u) :=
    p1by_fib_pre hG'o hG₃ (hf₀'.of_subset hd' fun u hu => hu.2.1.1) (fun u hu => hu.2.2.2) hNB
  refine ⟨G', hG'o, ⟨hu₁, ⟨hu₀', hu₂⟩, hu₀', hu₃⟩, fun u hu => hG₀G hu.2.1.1,
    fun u hu => hκ₁ hu.1, fun u => (NB (f' u)).comp ((R u).comp (NA (f u))),
    hNB'.comp hG'o ((hR.mono hG'o fun u hu => hu.1).comp hG'o hNA'), fun u hu hc F w hF hw => ?_⟩
  have H := (hr a ha.1 har (f u).2 (hs₂ _ hu.2.1.2)).2.1
  have H' := (hr a ha.1 har (f' u).2 (hs₃ _ hu.2.2.2)).2.1
  have f1 := (HA _ hu.2.1.2 H).1 F w hF hw
  have hν : IsAntiOff jStd sphere3 ncMU (p1bvtNA H F) :=
    p1bvtNA_anti (π := p1bx6Par a) (l := fun _ => 1) H hF
  have h2 := p1bx7F_anti (g := g) (Ω := Ω) (D := D (κ u)) (ξ := p1bxXi a (ηe (f u).2))
    (ξ' := p1bxXi a (ηe (f' u).2)) (hhol _ (hκ₁ hu.1)) H'.hS (fun y h0 => by
      rw [p1bx8_base_ex H, p1bx8_base_ex H']; exact hc y h0) hν
  have f2 := HR u hu.1 _ _ h2 f1
  have f3 := (HB _ hu.2.2.2 H').2 _ _ h2 f2
  rw [p1bx8_NB H', p1bx8_mid H H' hc F] at f3
  exact f3

include hG hs1 hAs in
/-- **The far part as a family of fibre maps** near `u₀`: `x`, `x'` are the sections of the source
and of the target, `κ` is the parameter of the diffeomorphisms. -/
theorem p1buc1_exists_far (h1 : ∀ o, C.A.s0 o = 1) {r : ℝ} (hr : P1bx6Rad hA δ h0 hmono hD As r)
    {a : ℂ} (ha : a ∈ t4kΛ) (har : ‖a‖ < r) (haC : ‖a‖ < ntSpA1 C) {u₀ : QQ}
    {G : Set QQ} (hGo : IsOpen G) (hu₀ : u₀ ∈ G) {x x' : QQ → (EU) 0}
    (hx : IsScSmooth (E := parDom V W) (F := EU) G x)
    (hx' : IsScSmooth (E := parDom V W) (F := EU) G x')
    (hx₀ : ‖x u₀‖ < r) (hx₀' : ‖x' u₀‖ < r)
    (g : HolAutS2) {Ω : S2 → ℝ} (hΩ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ Ω)
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD' : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    (hhol : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y).comp (jStdMap y) =
      (jStdMap (D κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y))
    {κ : QQ → Pa} (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ u₀ ∈ Λ) :
    ∃ G' : Set QQ, IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib (V := V) (W := W) G' T ∧
        ∀ u ∈ G', (∀ y, Ω y ≠ 0 →
            g.φ (p1bu1G a (ηe (x u)) (D (κ u) y)) = p1bu1G a (ηe (x' u)) y) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 →
            repC ((p1bu1TrN ha (ηe (x' u)) (p1bu1_hU _)).B
              (p1bx8G ha (ηe (x u)) g Ω (D (κ u)) F) : Form E2 sphTree2.X) (T u w).1 := by
  have hG0 : IsScDomain (parDom V W) G := (relOpen_of_isOpen hGo).isScDomain
  have hc0 : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G fun _ => (0 : ℂ) :=
    p1buc_const_isScSmooth hG0 0
  exact p1buc1_exists_far0 C hAs hA δ h0 hmono hD hG hs1 h1 hr ha har haC hGo hu₀
    (hc0.scPair hG0 hx) (hc0.scPair hG0 hx') hx₀ hx₀' g hΩ hΛ hNf hD' hhol hκ hκ₀

end Far

/-! ## 2. The neck part -/

/-- The neck data at one point, over any index type. -/
theorem P1bxNeck.at_point {Q Q' P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {G : Set Q} {κ : Q → P} {aS aT : Q → ℂ} {D C : Q → S2D} {B : Set P}
    {N : ℕ} {h₁ : ℝ} {Ψp Ψm : P × (ℝ × ℝ) → ℝ × ℝ} (H : P1bxNeck G κ aS aT D C B N h₁ Ψp Ψm)
    {q : Q} (hq : q ∈ G) (a : Q' → ℂ) (v : Q') (hv : a v = aS q) :
    P1bxNeck ({v} : Set Q') (fun _ => κ q) a (fun _ => aT q) (fun _ => D q) (fun _ => C q) B N h₁
      Ψp Ψm where
  one_le := H.one_le
  maps := fun _ _ => H.maps hq
  mapP := H.mapP
  mapM := H.mapM
  dispP := H.dispP
  dispM := H.dispM
  lt_half := by rintro _ rfl; rw [hv]; exact H.lt_half q hq
  lt_half' := fun _ _ => H.lt_half' q hq
  zero_iff := by rintro _ rfl; rw [hv]; exact H.zero_iff q hq
  len := by rintro _ rfl; rw [hv]; exact H.len q hq
  main := by rintro _ rfl; rw [hv]; exact H.main q hq
  ghost := by rintro _ rfl; rw [hv]; exact H.ghost q hq

section Neck

variable (C : NTChart sphTree2 ntCentre2) (hC1 : ∀ o, C.A.s0 o = 1)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA C.δ C.h0 C.hmono) (hs1 : ∀ j, A.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

set_option hygiene false in
local notation "EU" => p1NEuSc hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "ηe" => p1NEta hA C.δ C.h0 C.hmono hD
set_option hygiene false in
local notation "QQ" => (parDom V W) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
set_option hygiene false in
local notation "rep0" => IsFormRep (A := p1bvA0 C) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)
set_option hygiene false in
local notation "v2" => valCLM (2 + 0) (δ_nonneg C.δ C.h0 C.hmono 0)
set_option hygiene false in
local notation "ξs" => p1bxXs C.δ C.h0 C.hmono hA hD
set_option hygiene false in
local notation "Us" => p1bxUo C.δ C.h0 C.hmono (p1bvA0 C) 0
set_option hygiene false in
local notation "F0" => fibreSc p1bvJ0 (p1bvA0 C) C.δ C.h0 C.hmono (p1bv_cst_dense C)
set_option hygiene false in
local notation "N1" => p1bxN1 C.δ C.h0 C.hmono (Module.finrank ℝ E2)

variable {G : Set QQ} {κ : QQ → P} {aS aT : QQ → ℂ} {x : QQ → (EU) 0}
  {D Cm : QQ → S2D} {B : Set P} {N : ℕ} {h₁ : ℝ}
  {Ψp Ψm : P × (ℝ × ℝ) → ℝ × ℝ} (H : P1bxNeck G κ aS aT D Cm B N h₁ Ψp Ψm)
  {b₀ : (p1ndtD2 C.δ C.h0 C.hmono) 0} (hb₀ : P1bxBg C.δ C.h0 C.hmono b₀)
  {g : HolAutS2} {O : Set E2} {Ge : E2 → E2} (Tg : P1bxTg g.φ O Ge) {S₀ S : ℝ}
  (hS₀ : 1 ≤ S₀) (hS : S₀ + 1 + h₁ + N ≤ S)

include hC1 hs1 H hb₀ Tg hS₀ hS

set_option maxHeartbeats 1600000 in
/-- **The neck part.** -/
theorem p1buc1_exists_neck (hG : IsOpen G)
    (haS : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G aS)
    (hx : IsScSmooth (E := parDom V W) (F := EU) G x) (hbs : b₀ ∈ (p1ndtD2 C.δ C.h0 C.hmono).smooth)
    (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const P) G κ)
    (hdisc : P1bx9Disc (p1bvA0 C) S)
    (hsm : ∀ q ∈ G, P1bxSmN C.δ C.h0 C.hmono hA hD (x q))
    (hreg : ∀ q ∈ G, P1bxReg O S₀ (aS q) (ηe (x q)))
    (hbig : ∀ q ∈ G, aS q ≠ 0 → 4 * N + 2 + 2 * S₀ ≤ glLength (aS q))
    (hDh : ∀ q ∈ G, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D q) y).comp (jStdMap y) =
      (jStdMap (D q y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D q) y))
    (hCh : ∀ q ∈ G, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm q) y).comp (jStdMap y) =
      (jStdMap (Cm q y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Cm q) y)) :
    ∃ T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0,
      P1BvFib (V := V) (W := W) (X := ntFib C) (Y := ntFib C) G T ∧
      ∀ q ∈ G, ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
        IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
        repC (F : Form E2 sphTree2.X) w.1 → ∃ ν : Form E2 twoSpheres,
          IsAntiOff p1bvJ0 twoSpheres (fun _ => (0 : E2)) ν ∧
          repC (p1bvUf ν : Form E2 sphTree2.X) (T q w).1 ∧
          (∀ z ∈ p1bxWp (aT q), ν (Sum.inl z) = p1bxTh S z • p1bxGaP g (D q) (aS q) (ηe (x q)) F z) ∧
          ∀ z ∈ p1bxWm (aT q), ν (Sum.inr z) = p1bxTh S z • p1bxGaM g (Cm q) (aS q) (ηe (x q)) F z := by
  classical
  have hS1 : 1 ≤ S := by have := H.one_le; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  have hS2 : 2 ≤ S := by have := H.one_le; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
  obtain ⟨Dn, hDn⟩ := p1bv_exists_dn C
  obtain ⟨Up, hUp⟩ := p1bv_exists_up C
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  have hc0 : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G fun _ => (0 : ℂ) :=
    p1buc_const_isScSmooth hGd 0
  have hf0 : IsScSmooth (E := parDom V W) (F := parDom ℂ EU) G fun q => ((0 : ℂ), x q) :=
    hc0.scPair hGd hx
  have hξ := IsScSmooth.comp hGd (isScDomain_univ _)
    (p1bx15_isScSmooth_Xs C hA hD hbs isOpen_univ) hf0 (mapsTo_univ _ _)
  have hF := contDiff_p1bxFc Tg.smooth
  let Em := scCodRestrict (p1bv_cst_dense C) (p1bxEm C.δ C.h0 C.hmono S h₁ (p1bvA0 C))
    (p1bx15_Em_mem C hdisc hS2 hC1 h₁)
  let NP : QQ → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] (N1) 0 := fun q =>
    p1bxNP (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF Ψp (aS q) (κ q) (ξs b₀ (x q))
  let NM : QQ → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] (N1) 0 := fun q =>
    p1bxNM (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF Ψm (aS q) (κ q) (ξs b₀ (x q))
  have hNP : P1BvFib (V := V) (W := W) G NP :=
    p1bxNP_fib (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF hG H.mapP haS H.lt_half hκ
      H.maps hξ
  have hNM : P1BvFib (V := V) (W := W) G NM :=
    p1bxNM_fib (2 * N + 1) isCutoff_stdCutoff C.δ C.h0 C.hmono hF hG H.mapM haS H.lt_half hκ
      H.maps hξ
  let Pm : QQ → (p1bxNk C.δ C.h0 C.hmono (Module.finrank ℝ E2)) 0 →L[ℝ] ((N1).prod (N1)) 0 :=
    fun q => ((inlSc (N1) (N1)) 0).comp (NP q) + ((inrSc (N1) (N1)) 0).comp (NM q)
  have hPm : P1BvFib (V := V) (W := W) G Pm :=
    ((P1BvFib.op hG (inlSc (N1) (N1))).comp hG hNP).add hG
      ((P1BvFib.op hG (inrSc (N1) (N1))).comp hG hNM)
  let Ed := (p1bxUo C.δ C.h0 C.hmono (p1bvA0 C)).comp Dn
  refine ⟨fun q => ((Up.comp Em) 0).comp ((Pm q).comp (Ed 0)),
    (P1BvFib.op hG (Up.comp Em)).comp hG (hPm.comp hG (P1BvFib.op hG Ed)), ?_⟩
  intro q hq F w hFa hr
  have hw := hDn F w hr
  set u := Us (Dn 0 w) with hu
  set om : ((N1).prod (N1)) 0 := (NP q u, NM q u) with hom
  have hPu : Pm q u = om := by
    refine Prod.ext ?_ ?_
    · exact add_zero (NP q u)
    · exact zero_add (NM q u)
  set γp := p1bxGaP g (D q) (aS q) (ηe (x q)) F with hγp
  set γm := p1bxGaM g (Cm q) (aS q) (ηe (x q)) F with hγm
  have H1 : P1bxNeck ({(aS q, x q)} : Set ((parDom ℂ EU) 0)) (fun _ => κ q)
      (fun v : (parDom ℂ EU) 0 => v.1) (fun _ => aT q) (fun _ => D q) (fun _ => Cm q) B N h₁
      Ψp Ψm := H.at_point hq (fun v => v.1) (aS q, x q) rfl
  have hm1 : ((aS q, x q) : (parDom ℂ EU) 0) ∈ ({(aS q, x q)} : Set ((parDom ℂ EU) 0)) := rfl
  have a1 := p1bx14_GaP_ae C hC1 hA hD hs1 H1 hb₀ Tg hS₀ hS hm1 (hsm q hq) (hreg q hq) (hbig q hq)
    hFa hw
  have a2 := p1bx14_GaM_ae C hC1 hA hD hs1 H1 hb₀ Tg hS₀ hS hm1 (hsm q hq) (hreg q hq) (hbig q hq)
    hFa hw
  obtain ⟨ν, n1, n2, n3, n4⟩ := p1bxEm_exists C.δ C.h0 C.hmono h₁ (p1bvA0_std C) hC1 hdisc hS2 om
    (p1bxWp (aT q) \ {pt 2}) (p1bxWm (aT q) \ {pt 2}) γp γm (fun z hz h => by
      obtain ⟨p, rfl, hp⟩ := p1bx15_point hS1 hz.2 h
      exact p1bx15_GaP_anti H Tg hS₀ hS hq (hreg q hq) (hbig q hq) hFa (hDh q hq) hp hz.1)
    (fun z hz h => by
      obtain ⟨p, rfl, hp⟩ := p1bx15_point hS1 hz.2 h
      exact p1bx15_GaM_anti H Tg hS₀ hS hq (hreg q hq) (hbig q hq) hFa (hCh q hq) hp hz.1)
    (by
      filter_upwards [(Neck.measurePreserving_shT (1 + h₁) 0).quasiMeasurePreserving.ae a1]
        with p h1 hW hp k
      have e : ((Neck.shT (1 + h₁) 0 p).1 + h₁ + 1, (Neck.shT (1 + h₁) 0 p).2) = (p.1, Neck.rot 0 p.2) :=
        Prod.ext (by change p.1 - (1 + h₁) + h₁ + 1 = p.1; ring) rfl
      rw [e] at h1
      rw [p1bx11_PS_rot, p1bx11_DS_rot, sub_zero] at h1
      exact h1 hW.1 (by change S < p.1 - (1 + h₁) + h₁ + 1; linarith) k)
    (by
      filter_upwards [(measurePreserving_rfT (1 + h₁) 0).quasiMeasurePreserving.ae a2]
        with p h1 hW hp k
      obtain ⟨m, hm⟩ := Neck.rot_int p.2 0
      have e : (h₁ - (rfT (1 + h₁) 0 p).1 + 1, -(rfT (1 + h₁) 0 p).2) =
          (p.1, p.2 + ((-m : ℤ) : ℝ)) :=
        Prod.ext (by change h₁ - (1 + h₁ - p.1) + 1 = p.1; ring)
          (by change -(Neck.rot p.2 0) = _; rw [hm]; push_cast; ring)
      rw [e] at h1
      rw [zyPS_add_int, zyDS_add_int] at h1
      exact h1 hW.1 (by change S < h₁ - (1 + h₁ - p.1) + 1; linarith) k)
  let ν' : Form E2 twoSpheres := fun x => match x with
    | Sum.inl z => if z = pt 2 then p1bxTh S z • γp z else ν (Sum.inl z)
    | Sum.inr z => if z = pt 2 then p1bxTh S z • γm z else ν (Sum.inr z)
  have l1 : ∀ z : S2, z ≠ pt 2 → ν' (Sum.inl z) = ν (Sum.inl z) := fun z hz => if_neg hz
  have l2 : ∀ z : S2, z ≠ pt 2 → ν' (Sum.inr z) = ν (Sum.inr z) := fun z hz => if_neg hz
  refine ⟨ν', ?_, ?_, fun z hz => ?_, fun z hz => ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := p1bx15_isOff hx
    have e : ν' x = ν x := by
      rcases x with z | z
      · exact l1 z fun h => h1 (congrArg Sum.inl h)
      · exact l2 z fun h => h2 (congrArg Sum.inr h)
    rw [e]
    exact n1 x hx
  · refine hUp ν' _ ?_
    have e : (Em 0 (Pm q (Ed 0 w))).1 = p1bxEm C.δ C.h0 C.hmono S h₁ (p1bvA0 C) 0 om :=
      congrArg (p1bxEm C.δ C.h0 C.hmono S h₁ (p1bvA0 C) 0) hPu
    refine p1bx13_modify (p1bvA0_std C) hdisc (ν := ν) ?_ l1 l2
    exact e ▸ n2
  · by_cases h : z = pt 2
    · exact if_pos h
    · exact (l1 z h).trans (n3 z ⟨hz, h⟩)
  · by_cases h : z = pt 2
    · exact if_pos h
    · exact (l2 z h).trans (n4 z ⟨hz, h⟩)

end Neck

end GWMemoir

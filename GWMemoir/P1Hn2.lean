import GWMemoir.P1Hn1

/-!
# The far part over the glued spheres, for a target map depending on the point

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52, and Theorem 2.55, pp. 57–60), Theorem 5.1 (pp. 135–147) and Lemma 3.17 (pp. 72–74).

The far part of `GWMemoir.P1BunX8`, `GWMemoir.P1BunWa1` and `GWMemoir.P1BunU2` for automorphisms
`g_{λ,y}` of the target which depend on parameters `λ` and on the point `y`.

* `p1hn8G`: the form `Ω · dg_y ∘ D^*(H_{a, η} F)`; `p1hn8_mid`;
* `p1hnOmP`, `p1hnOmM`: the forms `dg_z ∘ D^* W^±`;
* **`p1hn2_exists_far`**: the family of fibre maps for a fixed gluing parameter, between charts
  with two different centres;
* **`p1hn2_far1`**, **`p1hn2_far2`**: the far parts of the two spheres, written without a gluing
  parameter.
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

/-! ## 1. The forms -/

section Forms

/-- **`Ω · dg_y ∘ D^*(H_{a, η} F)`**, `dg_y` at the values of `G_a(η) ∘ D`. -/
def p1hn8G {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres) (G : S2 → HolAutS2) (Ω : S2 → ℝ)
    (D : S2D) (F : Form E2 twoSpheres) : Form E2 sphere3 := fun y => p1bx8G ha η (G y) Ω D F y

/-- **`dg_z` applied to `W⁺`**, pulled back by `D`. -/
def p1hnOmP (G : S2 → HolAutS2) (D : S2D) (b : ℂ) (η : Section E2 twoSpheres)
    (F : Form E2 twoSpheres) : Form E2 sphere3 := fun z => p1bxOmP (G z) D b η F z

/-- `dg_w` applied to `W⁻`, pulled back by `D`. -/
def p1hnOmM (G : S2 → HolAutS2) (D : S2D) (b : ℂ) (η : Section E2 twoSpheres)
    (F : Form E2 twoSpheres) : Form E2 sphere3 := fun w => p1bxOmM (G w) D b η F w

variable {a : ℂ} {η η' : Section E2 twoSpheres} {ξ ξ' : Section E2 sphere3} {G : S2 → HolAutS2}
  {Ω : S2 → ℝ} {D : S2D}

lemma p1hn8G_at (ha : a ∈ t4kΛ) (g : HolAutS2) (F : Form E2 twoSpheres) (y : S2) :
    p1bx8G ha η g (p1hnAt Ω y) D F y = p1bx8G ha η g Ω D F y := by
  refine ContinuousLinearMap.ext fun v => ?_
  change p1hnAt Ω y y • (_ : E2) = Ω y • (_ : E2)
  rw [p1hnAt_self]

/-- `Γ(ξ') · Φ(Γ(ξ)⁻¹ H F) = Ω · dg_y ∘ D^*(H F)`. -/
lemma p1hn8_mid (H : P1BvtBase a p1bxIdD η p1bxId ξ) (H' : P1BvtBase a p1bxIdD η' p1bxId ξ')
    (h : ∀ y, Ω y ≠ 0 → (G y).φ (p1bu1G a η (D y)) = p1bu1G a η' y) (F : Form E2 twoSpheres) :
    p1bu1Mz (fun y => ncM_localAddition.transport jStd (ncMU y) (ξ' y))
      (p1hnF G Ω D ξ ξ' (p1bvtNA H F)) = p1hn8G H.ha η G Ω D F := by
  funext y
  have h1 := congrFun (p1bx8_mid H H' (g := G y) (Ω := p1hnAt Ω y) (D := D) (fun z hz => by
    obtain ⟨rfl, h2⟩ := p1hnAt_ne hz
    exact h z h2) F) y
  refine Eq.trans ?_ (h1.trans (p1hn8G_at (Ω := Ω) H.ha (G y) F y))
  exact congrArg (fun T : E2 →L[ℝ] E2 =>
    (ncM_localAddition.transport jStd (ncMU y) (ξ' y)).comp T)
      (p1hn7F_at (Ω := Ω) (G y) D ξ ξ' (p1bvtNA H F) y).symm

variable {c : ℂ} (hc : c ∈ t4kΛ) (F : Form E2 twoSpheres)

lemma p1hn8G_van {z : S2} (h : Ω z = 0) : p1hn8G hc η G Ω D F z = 0 := p1buc2_G_van hc F h

/-- Only the automorphisms at the points of the support of `Ω` enter. -/
lemma p1hn8G_congr {G' : S2 → HolAutS2} (h : ∀ y, Ω y ≠ 0 → G y = G' y) :
    p1hn8G hc η G Ω D F = p1hn8G hc η G' Ω D F := by
  funext y
  by_cases h0 : Ω y = 0
  · exact (p1hn8G_van hc F h0).trans (p1hn8G_van hc F h0).symm
  · change p1bx8G hc η (G y) Ω D F y = p1bx8G hc η (G' y) Ω D F y
    rw [h y h0]

/-- The far form on the first sphere, where `β_c ∘ D = 1` on the support of `Ω`. -/
lemma p1hn8G_one {z : S2} (h : Ω z ≠ 0 → zyB c (D z) = 1) :
    p1hn8G hc η G Ω D F z = Ω z • p1hnOmP G D 0 η F z := p1buc2_G1 hc F h

/-- The far form of the second sphere, read on the first by `I_c`. -/
lemma p1hn8G_two {w : S2} (h : Ω w ≠ 0 → zyB c (t4kI c (D w)) = 0) :
    zwPull (t4kI c) (p1hn8G hc η (fun z => G (t4kI c z)) (fun z => Ω (t4kI c z)) (p1bxHat c D) F)
      w = Ω w • p1hnOmM G D 0 η F w := by
  have e := p1buc2_G2 hc (g := G w) (η := η) F h
  refine Eq.trans ?_ e
  refine ContinuousLinearMap.ext fun v => ?_
  change p1bx8G hc η (G (t4kI c (t4kI c w))) (fun z => Ω (t4kI c z)) (p1bxHat c D) F (t4kI c w) _ =
    p1bx8G hc η (G w) (fun z => Ω (t4kI c z)) (p1bxHat c D) F (t4kI c w) _
  rw [t4kI_invol hc]

end Forms

/-! ## 2. The far part for a fixed gluing parameter -/

section Far

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ h0 hmono) (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGB : GlueCharts B) (hsB : ∀ j, B.s0 j = 1)
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]
  {Pg : Type} [NormedAddCommGroup Pg] [NormedSpace ℝ Pg] [FiniteDimensional ℝ Pg]

local notation "EA" => p1NEuSc hA δ h0 hmono hD
local notation "EB" => p1NEuSc hB δ h0 hmono hDB
local notation "ηA" => p1NEta hA δ h0 hmono hD
local notation "ηB" => p1NEta hB δ h0 hmono hDB
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

include hG hs1 hGB hsB hAs in
/-- **The far part as a family of fibre maps** near `s₀`: `x(s)` is the section of the source,
`x'(s)` the section of the target, `κ(s)` the parameter of the diffeomorphisms, `l(s)` that of the
automorphisms of the target and of the function `Ω`. -/
theorem p1hn2_exists_far (h1 : ∀ o, C.A.s0 o = 1) {s₀ : (parDom V W) 0} {G : Set ((parDom V W) 0)}
    (hGo : IsOpen G) (hs₀ : s₀ ∈ G) {x : (parDom V W) 0 → EA 0} {x' : (parDom V W) 0 → EB 0}
    (hx : IsScSmooth G x) (hx' : IsScSmooth G x') {r : ℝ}
    (hr : P1bwtRad hA δ h0 hmono hD As (x s₀) r) (hr' : P1bwtRad hB δ h0 hmono hDB As (x' s₀) r)
    {a : ℂ} (ha : a ∈ t4kΛ) (har : ‖a‖ < r) (haC : ‖a‖ < ntSpA1 C)
    {Λg : Set Pg} (hΛg : IsOpen Λg) {gf : Pg → S2 → HolAutS2} (hg : P1hnTg Λg gf)
    {Ω : Pg × S2 → ℝ} (hΩ : ∀ b ∈ Λg, ∀ y,
      ContMDiffAt (𝓘(ℝ, Pg).prod 𝓘(ℝ, E2)) 𝓘(ℝ, ℝ) ∞ Ω (b, y))
    {l : (parDom V W) 0 → Pg} (hls : IsScSmooth (E := parDom V W) (F := ScBanach.const Pg) G l)
    (hl₀ : l s₀ ∈ Λg)
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD' : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    (hhol : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y).comp (jStdMap y) =
      (jStdMap (D κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y))
    {κ : (parDom V W) 0 → Pa} (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ s₀ ∈ Λ) :
    ∃ G' : Set ((parDom V W) 0), IsOpen G' ∧ s₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ T : (parDom V W) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib G' T ∧
        ∀ s ∈ G', (∀ y, Ω (l s, y) ≠ 0 →
            (gf (l s) y).φ (p1bu1G a (ηA (x s)) (D (κ s) y)) = p1bu1G a (ηB (x' s)) y) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 →
            repC ((p1bu1TrN ha (ηB (x' s)) (p1bu1_hU _)).B
              (p1hn8G ha (ηA (x s)) (gf (l s)) (fun y => Ω (l s, y)) (D
                  (κ s)) F) : Form E2 sphTree2.X) (T s w).1 := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨m, hm⟩ := p1bwt_exists_m hAs C.δ C.h0 C.hmono hA δ h0 hmono hD hG hs1 ha
  obtain ⟨m', hm'⟩ := p1bwt_exists_m hAs C.δ C.h0 C.hmono hB δ h0 hmono hDB hGB hsB ha
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hGo).isScDomain
  have hzero : IsScSmooth (E := parDom V W) (F := ScBanach.const ℂ) G (fun _ => (0 : ℂ)) :=
    (ncMap_isScSmooth_of (fun m _ => ⟨(0 : ℂ), by rw [ScBanach.const_toBase]⟩)
      fun m => contDiff_const).of_subset hGd (subset_univ _)
  -- the points of the two base families
  set f : (parDom V W) 0 → (parDom ℂ EA) 0 := fun s => ((0 : ℂ), x s) with hf
  set f' : (parDom V W) 0 → (parDom ℂ EB) 0 := fun s => ((0 : ℂ), x' s) with hf'
  have hfs : IsScSmooth (E := parDom V W) (F := parDom ℂ EA) G f := hzero.scPair hGd hx
  have hfs' : IsScSmooth (E := parDom V W) (F := parDom ℂ EB) G f' := hzero.scPair hGd hx'
  have hxc : ContinuousOn x G := hx.isSc1.isSc0.continuousOn_base
  have hxc' : ContinuousOn x' G := hx'.isSc1.isSc0.continuousOn_base
  have hev : ∀ᶠ s in 𝓝 s₀, s ∈ G ∧
      ((∀ y : S2, 2 * (1 / 4) ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηA (x s)) y : S2) : E3)) ∧
        P1BvtBase a p1bxIdD (ηA (x s)) p1bxId (p1bxXi a (ηA (x s)))) ∧
      ((∀ y : S2, 2 * (1 / 4) ≤ inner ℝ ((y : S2) : E3) ((p1bu1G a (ηB (x' s)) y : S2) : E3)) ∧
        P1BvtBase a p1bxIdD (ηB (x' s)) p1bxId (p1bxXi a (ηB (x' s)))) := by
    filter_upwards [hGo.mem_nhds hs₀,
      (hxc.continuousAt (hGo.mem_nhds hs₀)).eventually (hr a ha.1 har),
      (hxc'.continuousAt (hGo.mem_nhds hs₀)).eventually (hr' a ha.1 har)] with s h1 h2 h3
    exact ⟨h1, ⟨h2.1, h2.2.1⟩, ⟨h3.1, h3.2.1⟩⟩
  obtain ⟨G₀, hG₀s, hG₀o, hs₀'⟩ := _root_.mem_nhds_iff.1 hev
  have hG₀G : G₀ ⊆ G := fun s hs => (hG₀s hs).1
  have hd₀ : IsScDomain (parDom V W) G₀ := (relOpen_of_isOpen hG₀o).isScDomain
  obtain ⟨G₁, hG₁, hu₁, hs₁, hκ₁, R, hR, HR⟩ := p1hn_exists_far hAs C.δ C.h0 C.hmono GS hG₀o hs₀'
    (m := fun s => m (f s)) (m' := fun s => m' (f' s))
    (IsScSmooth.comp hd₀ (isScDomain_univ _) hm.1 (hfs.of_subset hd₀ hG₀G) (mapsTo_univ _ _))
    (IsScSmooth.comp hd₀ (isScDomain_univ _) hm'.1 (hfs'.of_subset hd₀ hG₀G) (mapsTo_univ _ _))
    (ξ := fun s => p1bxXi a (ηA (x s))) (ξ' := fun s => p1bxXi a (ηB (x' s)))
    (fun s => (hm.2 (f s)).1)
    (fun s hs => (hm.2 (f s)).2 (hG₀s hs).2.1.1) (fun s hs => (hm'.2 (f' s)).2 (hG₀s hs).2.2.1)
    (hr a ha.1 har).self_of_nhds.2.2 (hr' a ha.1 har).self_of_nhds.2.2
    hΛg hg hΩ (hls.of_subset hd₀ hG₀G) hl₀ hΛ hNf hD' (hκ.of_subset hd₀ hG₀G) hκ₀
  obtain ⟨G₂, hG₂, hu₂, NA, _, hNA, _, HA⟩ := p1bwt_local C hAs C.δ C.h0 C.hmono hA δ h0 hmono hD
    GS h1 hr ha.1 har haC hm 0
  obtain ⟨G₃, hG₃, hu₃, _, NB, _, hNB, HB⟩ := p1bwt_local C hAs C.δ C.h0 C.hmono hB δ h0 hmono hDB
    GS h1 hr' ha.1 har haC hm' 0
  have hfc : ContinuousOn f G := hfs.isSc1.isSc0.continuousOn_base
  have hfc' : ContinuousOn f' G := hfs'.isSc1.isSc0.continuousOn_base
  set G' : Set ((parDom V W) 0) := G₁ ∩ ((G₀ ∩ f ⁻¹' G₂) ∩ (G₀ ∩ f' ⁻¹' G₃)) with hG'
  have hG'o : IsOpen G' := hG₁.inter (((hfc.mono hG₀G).isOpen_inter_preimage hG₀o hG₂).inter
    ((hfc'.mono hG₀G).isOpen_inter_preimage hG₀o hG₃))
  have hd' : IsScDomain (parDom V W) G' := (relOpen_of_isOpen hG'o).isScDomain
  have hG'G : G' ⊆ G := fun s hs => hG₀G hs.2.1.1
  have hNA' : P1BvFib G' fun s => NA (f s) :=
    p1by_fib_pre hG'o hG₂ (hfs.of_subset hd' hG'G) (fun s hs => hs.2.1.2) hNA
  have hNB' : P1BvFib G' fun s => NB (f' s) :=
    p1by_fib_pre hG'o hG₃ (hfs'.of_subset hd' hG'G) (fun s hs => hs.2.2.2) hNB
  refine ⟨G', hG'o, ⟨hu₁, ⟨hs₀', hu₂⟩, hs₀', hu₃⟩, hG'G,
    fun s hs => hκ₁ hs.1, fun s => (NB (f' s)).comp ((R s).comp (NA (f s))),
    hNB'.comp hG'o ((hR.mono hG'o fun s hs => hs.1).comp hG'o hNA'),
    fun s hs hc F w hF hw => ?_⟩
  have H := (hG₀s hs.2.1.1).2.1.2
  have H' := (hG₀s hs.2.1.1).2.2.2
  have f1 := (HA (f s) hs.2.1.2 H).1 F w hF hw
  have hν : IsAntiOff jStd sphere3 ncMU (p1bvtNA H F) :=
    p1bvtNA_anti (π := p1bx6Par a) (l := fun _ => 1) H hF
  have h2 := p1hnF_anti (G := gf (l s)) (Ω := fun y => Ω (l s, y)) (D := D (κ s)) (ξ := p1bxXi a
      (ηA (x s)))
    (ξ' := p1bxXi a (ηB (x' s))) (hhol _ (hκ₁ hs.1)) H'.hS (fun y h0 => by
      rw [p1bx8_base_ex H, p1bx8_base_ex H']; exact hc y h0) hν
  have f2 := HR s hs.1 _ _ h2 f1
  have f3 := (HB (f' s) hs.2.2.2 H').2 _ _ h2 f2
  rw [p1bx8_NB H', p1hn8_mid H H' hc F] at f3
  exact f3

end Far

/-! ## 3. The far parts of the two spheres -/

section Two

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGB : GlueCharts B) (hsB : ∀ j, B.s0 j = 1)
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]
  {Pg : Type} [NormedAddCommGroup Pg] [NormedSpace ℝ Pg] [FiniteDimensional ℝ Pg]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {W : ScBanach}

set_option hygiene false in
local notation "EA" => p1NEuSc hA δ h0 hmono hD
set_option hygiene false in
local notation "EB" => p1NEuSc hB δ h0 hmono hDB
set_option hygiene false in
local notation "ηA" => p1NEta hA δ h0 hmono hD
set_option hygiene false in
local notation "ηB" => p1NEta hB δ h0 hmono hDB
set_option hygiene false in
local notation "QQ" => (parDom V W) 0
set_option hygiene false in
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

variable (h1 : ∀ o, C.A.s0 o = 1) {r : ℝ} (hr0 : 0 < r) {u₀ : QQ}
    {G : Set QQ} (hGo : IsOpen G) (hu₀ : u₀ ∈ G) {x : QQ → (EA) 0} {x' : QQ → (EB) 0}
    (hx : IsScSmooth (E := parDom V W) (F := EA) G x)
    (hx' : IsScSmooth (E := parDom V W) (F := EB) G x')
    (hr : P1bwtRad hA δ h0 hmono hD As (x u₀) r)
    (hr' : P1bwtRad hB δ h0 hmono hDB As (x' u₀) r)
    {Λg : Set Pg} (hΛg : IsOpen Λg) {gf : Pg → S2 → HolAutS2} (hg : P1hnTg Λg gf)
    {l : QQ → Pg} (hls : IsScSmooth (E := parDom V W) (F := ScBanach.const Pg) G l)
    (hl₀ : l u₀ ∈ Λg) {Ω : S2 → ℝ} (hΩ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ Ω) {S : ℝ}
    (hΩS : ∀ z, Ω z ≠ 0 → p1nsHt z ≤ p1nnHs S)
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD' : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    (hhol : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y).comp (jStdMap y) =
      (jStdMap (D κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y))
    {κ : QQ → Pa} (hκ : IsScSmooth (E := parDom V W) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ u₀ ∈ Λ) (hfix : D (κ u₀) (pt 2) = pt 2)

include hG hs1 hGB hsB hAs h1 hr0 hr hr' hGo hu₀ hx hx' hΛg hg hls hl₀ hΩ hΩS hΛ hNf hD' hhol hκ
    hκ₀ hfix

/-- **The far part of the first sphere.** -/
theorem p1hn2_far1 :
    ∃ G' : Set QQ, IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib (V := V) (W := W) G' T ∧
        ∀ u ∈ G', (∀ y, Ω y ≠ 0 → (gf (l u) y).φ (p1bxPre (ηA (x u)) (Sum.inl (D (κ u) y))) =
            p1bxPre (ηB (x' u)) (Sum.inl y)) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 → ∃ μ : Form E2 twoSpheres,
              repC (μ : Form E2 sphTree2.X) (T u w).1 ∧
              (∀ z, (p1bu1M (ηB (x' u)) z).comp (μ (Sum.inl z)) =
                Ω z • p1hnOmP (gf (l u)) (D (κ u)) 0 (ηA (x u)) F z) ∧
              (∀ z, Ω z = 0 → μ (Sum.inl z) = 0) ∧ ∀ z, μ (Sum.inr z) = 0 := by
  obtain ⟨S', hS', hev⟩ := p1bx17_maps hΛ hNf hD' hκ₀ hfix S
  obtain ⟨c, hc, hcr, hcA, c1, c2⟩ := p1buc2_exists_c C hr0 S'
  obtain ⟨G₁, hG₁, hu₁, hs₁, hm₁, T, hT, HT⟩ := p1hn2_exists_far C hAs δ h0 hmono hA hD hG hs1
    hB hDB hGB hsB h1 hGo hu₀ hx hx' hr hr' hc hcr hcA hΛg hg (Ω := fun q => Ω q.2)
    (fun b _ y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (b, y)
        (hΩ y) contMDiffAt_snd) hls hl₀ hΛ hNf hD' hhol hκ hκ₀
  have hκc : ContinuousAt κ u₀ := (hκ.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  obtain ⟨G₂, hG₂, hG₂o, hu₂⟩ := _root_.mem_nhds_iff.1 (hκc.eventually hev)
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂o, ⟨hu₁, hu₂⟩, fun u hu => hs₁ hu.1, fun u hu => hm₁ hu.1, T,
    hT.mono (hG₁.inter hG₂o) inter_subset_left, fun u hu hrel F w hF hw => ?_⟩
  have low : ∀ z, Ω z ≠ 0 → zyB c z = 1 := fun z hz =>
    c1 z ((hΩS z hz).trans (p1nnHs_mono' hS'))
  have low' : ∀ z, Ω z ≠ 0 → zyB c (D (κ u) z) = 1 := fun z hz => c1 _ (hG₂ hu.2 z (hΩS z hz))
  have h := HT u hu.1 (fun y hy => by
    rw [p1bx10_G_one _ (low' y hy), p1bx10_G_one _ (low y hy)]; exact hrel y hy) F w hF hw
  refine ⟨_, h, fun z => ?_, fun z hz => ?_, fun z => ?_⟩
  · by_cases hz : Ω z = 0
    · rw [p1bx10_B_van hc _ (p1hn8G_van hc F hz), hz, zero_smul, ContinuousLinearMap.comp_zero]
    · rw [p1bx10_B_one hc _ (low z hz), p1hn8G_one hc F fun _ => low' z hz]
  · exact p1bx10_B_van hc _ (p1hn8G_van hc F hz)
  · refine p1bx10_B_van2 hc _ ?_
    by_cases hz : Ω (t4kI c z) = 0
    · exact Or.inl (p1hn8G_van hc F hz)
    · exact Or.inr (low _ hz)

/-- **The far part of the second sphere.** -/
theorem p1hn2_far2 :
    ∃ G' : Set QQ, IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ T : QQ → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib (V := V) (W := W) G' T ∧
        ∀ u ∈ G', (∀ y, Ω y ≠ 0 → (gf (l u) y).φ (p1bxPre (ηA (x u)) (Sum.inr (D (κ u) y))) =
            p1bxPre (ηB (x' u)) (Sum.inr y)) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 → ∃ μ : Form E2 twoSpheres,
              repC (μ : Form E2 sphTree2.X) (T u w).1 ∧
              (∀ z, (p1bxKM (ηB (x' u)) z).comp (μ (Sum.inr z)) =
                Ω z • p1hnOmM (gf (l u)) (D (κ u)) 0 (ηA (x u)) F z) ∧
              (∀ z, Ω z = 0 → μ (Sum.inr z) = 0) ∧ ∀ z, μ (Sum.inl z) = 0 := by
  obtain ⟨S', hS', hev⟩ := p1bx17_maps hΛ hNf hD' hκ₀ hfix S
  obtain ⟨c, hc, hcr, hcA, c1, c2⟩ := p1buc2_exists_c C hr0 S'
  obtain ⟨G₁, hG₁, hu₁, hs₁, hm₁, T, hT, HT⟩ := p1hn2_exists_far C hAs δ h0 hmono hA hD hG hs1
    hB hDB hGB hsB h1 hGo hu₀ hx hx' hr hr' hc hcr hcA hΛg (hg.comp_pt (t4kI c).contMDiff)
    (Ω := fun q => Ω (t4kI c q.2))
    (fun b _ y => ContMDiffAt.comp (I' := 𝓘(ℝ, E2)) (g := Ω ∘ t4kI c) (b, y)
      ((hΩ.comp (t4kI c).contMDiff) y)
      contMDiffAt_snd) hls hl₀ hΛ
    (Nf := fun p => t4kI c (Nf (p.1, t4kI c p.2)))
    (fun κ hκ y => by
      have h1 : ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) ∞
          (fun p : Pa × S2 => (p.1, t4kI c p.2)) (κ, y) :=
        contMDiffAt_fst.prodMk ((t4kI c).contMDiff.contMDiffAt.comp (κ, y) contMDiffAt_snd)
      exact (t4kI c).contMDiff.contMDiffAt.comp (κ, y)
        (ContMDiffAt.comp (κ, y) (hNf κ hκ (t4kI c y)) h1))
    (D := fun κ => p1bxHat c (D κ))
    (fun κ hκ y => congrArg (t4kI c) (hD' κ hκ (t4kI c y)))
    (fun κ hκ => p1bx17_holo_trans (p1bx17_holo_trans (p1bx17_I_holo c) (hhol κ hκ))
      (p1bx17_I_holo c)) hκ hκ₀
  have hκc : ContinuousAt κ u₀ := (hκ.isSc1.isSc0.continuousOn_base).continuousAt (hGo.mem_nhds hu₀)
  obtain ⟨G₂, hG₂, hG₂o, hu₂⟩ := _root_.mem_nhds_iff.1 (hκc.eventually hev)
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂o, ⟨hu₁, hu₂⟩, fun u hu => hs₁ hu.1, fun u hu => hm₁ hu.1, T,
    hT.mono (hG₁.inter hG₂o) inter_subset_left, fun u hu hrel F w hF hw => ?_⟩
  have low : ∀ z, Ω z ≠ 0 → zyB c (t4kI c z) = 0 := fun z hz =>
    c2 z ((hΩS z hz).trans (p1nnHs_mono' hS'))
  have low' : ∀ z, Ω z ≠ 0 → zyB c (t4kI c (D (κ u) z)) = 0 := fun z hz =>
    c2 _ (hG₂ hu.2 z (hΩS z hz))
  have h := HT u hu.1 (fun y hy => by
    have e1 := p1bx10_G_zero hc (ηB (x' u)) (low _ hy)
    rw [t4kI_invol hc] at e1
    have e2 : p1bu1G c (ηA (x u)) (p1bxHat c (D (κ u)) y) =
        p1bxPre (ηA (x u)) (Sum.inr (D (κ u) (t4kI c y))) := p1bx10_G_zero hc _ (low' _ hy)
    rw [e1]
    exact (congrArg (gf (l u) (t4kI c y)).φ e2).trans (hrel _ hy)) F w hF hw
  have van : ∀ z, Ω z = 0 →
      p1hn8G hc (ηA (x u)) (fun z => gf (l u) (t4kI c z)) (fun z => Ω (t4kI c z)) (p1bxHat c (D
          (κ u))) F (t4kI c z) = 0 :=
    fun z hz => p1hn8G_van hc F (Ω := fun z => Ω (t4kI c z)) (by
      change Ω (t4kI c (t4kI c z)) = 0; rw [t4kI_invol hc]; exact hz)
  refine ⟨_, h, fun z => ?_, fun z hz => ?_, fun z => ?_⟩
  · by_cases hz : Ω z = 0
    · rw [p1bx10_B_van2 hc _ (Or.inl (van z hz)), hz, zero_smul, ContinuousLinearMap.comp_zero]
    · rw [p1bx10_B_zero hc _ (low z hz), p1hn8G_two hc F fun _ => low' z hz]
  · exact p1bx10_B_van2 hc _ (Or.inl (van z hz))
  · by_cases hz : Ω (t4kI c z) = 0
    · exact p1bx10_B_van hc _ (p1hn8G_van hc F (Ω := fun z => Ω (t4kI c z)) hz)
    · refine p1bx10_B_van' hc _ ?_ _
      have := low _ hz
      rwa [t4kI_invol hc] at this

end Two

end GWMemoir

import GWMemoir.P1BunX7

/-!
# The far parts on the forms of `S² ∪ S²`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.55,
pp. 57–60) and Lemma 3.17 (pp. 72–74).  For a fixed small gluing parameter `a`, a holomorphic
automorphism `g` of the target, a smooth function `Ω` on `S²` and a smooth family of holomorphic
diffeomorphisms `D_κ`, the map

`F ↦ B_{a, η'}(Ω · dg ∘ D_κ^*(H_{a, η} F))`

on the forms anti-linear along `(id, e₂)`, `H` the filled gluing and `B` its inverse, is sc-smooth
in `F`, the parameter `κ` and the sections `η`, `η'`.  Where `b_a = 1` on the support of `Ω` it
transports the forms of the first sphere, where `b_a = 0` the forms of the second sphere, and it
does not depend on `a`.

* `p1bx8G`: the form `Ω · dg ∘ D^*(H_{a, η} F)`;
* **`p1bx8_exists_far`**: the family of fibre maps.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev GWMemoir.Neck

noncomputable section

namespace GWMemoir

local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-- **`Ω · dg ∘ D^*(H_{a, η} F)`**, `dg` at the values of `G_a(η) ∘ D`. -/
def p1bx8G {a : ℂ} (ha : a ∈ t4kΛ) (η : Section E2 twoSpheres) (g : HolAutS2) (Ω : S2 → ℝ)
    (D : S2D) (F : Form E2 twoSpheres) : Form E2 sphere3 :=
  p1bu1Mz (fun z => Ω z • g.d (p1bu1G a η (D z)))
    (zwPull D ((p1bu1TrN ha η (p1bu1_hU η)).H F))

section Base

variable {a : ℂ} {η η' : Section E2 twoSpheres} {ξ ξ' : Section E2 sphere3}

lemma p1bx8_base_ex (H : P1BvtBase a p1bxIdD η p1bxId ξ) (y : S2) :
    ncM_localAddition.ex ⟨ncMU y, ξ y⟩ = p1bu1G a η y := (H.hex y).symm

/-- `NA F = Γ(ξ)⁻¹ H F`. -/
lemma p1bx8_NA (H : P1BvtBase a p1bxIdD η p1bxId ξ) (F : Form E2 twoSpheres) (y : S2) (v : E2) :
    p1bvtNA H F y v = Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y))
      ((p1bu1TrN H.ha η (p1bu1_hU η)).H F y v) := by
  have e : p1bxId.d (p1bu1G a η y) = ContinuousLinearMap.id ℝ E2 := mfderiv_id
  have e2 : zwPull p1bxIdD ((p1bu1TrN H.ha η (p1bu1_hU η)).H F) =
      (p1bu1TrN H.ha η (p1bu1_hU η)).H F := p1bx_pull_id _
  change (Ring.inverse (ncM_localAddition.transport jStd (ncMU y) (ξ y)))
    (p1bxId.d (p1bu1G a η y) (zwPull p1bxIdD ((p1bu1TrN H.ha η (p1bu1_hU η)).H F) y v)) = _
  rw [e2]
  exact congrArg (fun T : E2 →L[ℝ] E2 => Ring.inverse (ncM_localAddition.transport jStd (ncMU y)
    (ξ y)) (T ((p1bu1TrN H.ha η (p1bu1_hU η)).H F y v))) e

/-- `NB ϖ = B(Γ(ξ) ϖ)`. -/
lemma p1bx8_NB (H : P1BvtBase a p1bxIdD η p1bxId ξ) (ϖ : Form E2 sphere3) :
    p1bvtNB H ϖ = (p1bu1TrN H.ha η (p1bu1_hU η)).B
      (p1bu1Mz (fun y => ncM_localAddition.transport jStd (ncMU y) (ξ y)) ϖ) := by
  have e2 : ∀ ζ : Form E2 sphere3, zwPull p1bxIdD.symm ζ = ζ := fun ζ => p1bx_pull_id ζ
  refine congrArg (p1bu1TrN H.ha η (p1bu1_hU η)).B ((e2 _).trans ?_)
  refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
  have e : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) p1bxId.ψ (p1bxId.φ (p1bu1G a η y)) =
      ContinuousLinearMap.id ℝ E2 := mfderiv_id
  exact congrArg (fun T : E2 →L[ℝ] E2 => T (ncM_localAddition.transport jStd (ncMU y) (ξ y)
    (ϖ y v))) e

/-- **`Γ(ξ') · F(NA F) = Ω dg D^*(H F)`**, for the map `p1bx7F`. -/
lemma p1bx8_mid (H : P1BvtBase a p1bxIdD η p1bxId ξ) (H' : P1BvtBase a p1bxIdD η' p1bxId ξ')
    {g : HolAutS2} {Ω : S2 → ℝ} {D : S2D}
    (h : ∀ y, Ω y ≠ 0 → g.φ (p1bu1G a η (D y)) = p1bu1G a η' y) (F : Form E2 twoSpheres) :
    p1bu1Mz (fun y => ncM_localAddition.transport jStd (ncMU y) (ξ' y))
      (p1bx7F g Ω D ξ ξ' (p1bvtNA H F)) = p1bx8G H.ha η g Ω D F := by
  refine funext fun y : S2 => ContinuousLinearMap.ext fun v => ?_
  have h' : Ω y ≠ 0 → g.φ (ncM_localAddition.ex ⟨ncMU (D y), ξ (D y)⟩) =
      ncM_localAddition.ex ⟨ncMU y, ξ' y⟩ := fun h0 => by
    rw [p1bx8_base_ex H, p1bx8_base_ex H']; exact h y h0
  have c : ∀ (z : S2) (ξ : Section E2 sphere3),
      IsUnit (ncM_localAddition.transport jStd (ncMU z) (ξ z)) → ∀ u : E2,
      ncM_localAddition.transport jStd (ncMU z) (ξ z)
        (Ring.inverse (ncM_localAddition.transport jStd (ncMU z) (ξ z)) u) = u := fun z ξ hu u =>
    congrArg (fun T : E2 →L[ℝ] E2 => T u) (Ring.mul_inverse_cancel _ hu)
  change ncM_localAddition.transport jStd (ncMU y) (ξ' y) (p1bx7F g Ω D ξ ξ' (p1bvtNA H F) y v) =
    Ω y • g.d (p1bu1G a η (D y)) ((p1bu1TrN H.ha η (p1bu1_hU η)).H F (D y)
      (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y v))
  rw [p1bx7F_apply _ h' v, map_smul, c y ξ' (H'.hS y)]
  refine congrArg (Ω y • ·) ?_
  refine (congrArg (g.d _) ((congrArg _ (p1bx8_NA H F (D y) _)).trans
    (c (D y) ξ (H.hS (D y)) _))).trans ?_
  exact congrArg (fun z : S2 => g.d z ((p1bu1TrN H.ha η (p1bu1_hU η)).H F (D y)
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) D y v))) (p1bx8_base_ex H (D y))

end Base

section Far

variable (C : NTChart sphTree2 ntCentre2)
  {As : SectionAtlas (E := E2) sphere3 ncMU} (hAs : DiscsInCharts As)
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hs1 : ∀ j, A.s0 j = 1)
  {Pa : Type} [NormedAddCommGroup Pa] [NormedSpace ℝ Pa] [FiniteDimensional ℝ Pa]

local notation "EU" => p1NEuSc hA δ h0 hmono hD
local notation "ηe" => p1NEta hA δ h0 hmono hD
local notation "repC" => IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono)

include hG hs1 hAs in
/-- **The far part as a family of fibre maps** near `u₀ = (t₀, x₀)`: `x'(u) = (f u).2` is the
second section, `κ(u)` the parameter of the diffeomorphisms. -/
theorem p1bx8_exists_far (h1 : ∀ o, C.A.s0 o = 1) {r : ℝ} (hr : P1bx6Rad hA δ h0 hmono hD As r)
    {a : ℂ} (ha : a ∈ t4kΛ) (har : ‖a‖ < r) (haC : ‖a‖ < ntSpA1 C) {u₀ : (parDom ℂ EU) 0}
    {G : Set ((parDom ℂ EU) 0)} (hGo : IsOpen G) (hu₀ : u₀ ∈ G) (hx₀ : ‖u₀.2‖ < r)
    {f : (parDom ℂ EU) 0 → (parDom ℂ EU) 0}
    (hf : IsScSmooth (E := parDom ℂ EU) (F := parDom ℂ EU) G f) (hx₀' : ‖(f u₀).2‖ < r)
    (g : HolAutS2) {Ω : S2 → ℝ} (hΩ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ Ω)
    {Λ : Set Pa} (hΛ : IsOpen Λ) {Nf : Pa × S2 → S2}
    (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, Pa).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
    {D : Pa → S2D} (hD' : ∀ κ ∈ Λ, ∀ y, D κ y = Nf (κ, y))
    (hhol : ∀ κ ∈ Λ, ∀ y : S2, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y).comp (jStdMap y) =
      (jStdMap (D κ y)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (D κ) y))
    {κ : (parDom ℂ EU) 0 → Pa} (hκ : IsScSmooth (E := parDom ℂ EU) (F := ScBanach.const Pa) G κ)
    (hκ₀ : κ u₀ ∈ Λ) :
    ∃ G' : Set ((parDom ℂ EU) 0), IsOpen G' ∧ u₀ ∈ G' ∧ G' ⊆ G ∧ MapsTo κ G' Λ ∧
      ∃ T : (parDom ℂ EU) 0 → (ntFib C) 0 →L[ℝ] (ntFib C) 0, P1BvFib G' T ∧
        ∀ u ∈ G', (∀ y, Ω y ≠ 0 →
            g.φ (p1bu1G a (ηe u.2) (D (κ u) y)) = p1bu1G a (ηe (f u).2) y) →
          ∀ (F : Form E2 twoSpheres) (w : (ntFib C) 0),
            IsAntiOff jStd sphTree2.X ntCentre2.fold (F : Form E2 sphTree2.X) →
            repC (F : Form E2 sphTree2.X) w.1 →
            repC ((p1bu1TrN ha (ηe (f u).2) (p1bu1_hU _)).B
              (p1bx8G ha (ηe u.2) g Ω (D (κ u)) F) : Form E2 sphTree2.X) (T u w).1 := by
  obtain ⟨GS⟩ := exists_glueData sphere3_chartsOnto As rfl
  obtain ⟨m, hm⟩ := p1bx6_exists_m hAs C.δ C.h0 C.hmono hA δ h0 hmono hD hG hs1 hr ha.1 har ha
  -- the neighbourhood on which everything is small
  have hcf : ContinuousOn f G := hf.isSc1.isSc0.continuousOn_base
  set G₀ : Set ((parDom ℂ EU) 0) := (G ∩ f ⁻¹' {v | ‖v.2‖ < r}) ∩ {v | ‖v.2‖ < r} with hG₀
  have hb : IsOpen {v : (parDom ℂ EU) 0 | ‖v.2‖ < r} :=
    isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  have hG₀o : IsOpen G₀ := (hcf.isOpen_inter_preimage hGo hb).inter hb
  have hG₀G : G₀ ⊆ G := fun u hu => hu.1.1
  have hd₀ : IsScDomain (parDom ℂ EU) G₀ := (relOpen_of_isOpen hG₀o).isScDomain
  have hf₀ := hf.of_subset hd₀ hG₀G
  obtain ⟨G₁, hG₁, hu₁, hs₁, hκ₁, R, hR, HR⟩ := p1bx7_exists_far hAs C.δ C.h0 C.hmono GS hG₀o
    (show u₀ ∈ G₀ from ⟨⟨hu₀, hx₀'⟩, hx₀⟩) (hm.1.of_subset hd₀ (subset_univ _))
    (IsScSmooth.comp hd₀ (isScDomain_univ _) hm.1 hf₀ (mapsTo_univ _ _))
    (ξ := fun u => p1bxXi a (ηe u.2)) (ξ' := fun u => p1bxXi a (ηe (f u).2))
    (fun u => (hm.2 u).1) (fun u => (hm.2 (f u)).1) (fun u hu => (hm.2 u).2 hu.2)
    (fun u hu => (hm.2 (f u)).2 hu.1.2) (hr a ha.1 har _ hx₀).2.2 (hr a ha.1 har _ hx₀').2.2
    g hΩ hΛ hNf hD' (hκ.of_subset hd₀ hG₀G) hκ₀
  obtain ⟨G₂, hG₂, hu₂, hs₂, NA, _, hNA, _, HA⟩ := p1bx6_local C hAs C.δ C.h0 C.hmono hA δ h0 hmono hD
    GS h1 hr ha.1 har haC hm hx₀
  obtain ⟨G₃, hG₃, hu₃, hs₃, _, NB, _, hNB, HB⟩ := p1bx6_local C hAs C.δ C.h0 C.hmono hA δ h0 hmono hD
    GS h1 hr ha.1 har haC hm hx₀'
  set G' : Set ((parDom ℂ EU) 0) := (G₁ ∩ G₂) ∩ (G₀ ∩ f ⁻¹' G₃) with hG'
  have hG'o : IsOpen G' := (hG₁.inter hG₂).inter
    ((hcf.mono hG₀G).isOpen_inter_preimage hG₀o hG₃)
  have hd' : IsScDomain (parDom ℂ EU) G' := (relOpen_of_isOpen hG'o).isScDomain
  have hNB' : P1BvFib G' fun u => NB (f u) :=
    p1by_fib_pre hG'o hG₃ (hf₀.of_subset hd' fun u hu => hu.2.1) (fun u hu => hu.2.2) hNB
  refine ⟨G', hG'o, ⟨⟨hu₁, hu₂⟩, ⟨⟨hu₀, hx₀'⟩, hx₀⟩, hu₃⟩, fun u hu => hG₀G hu.2.1,
    fun u hu => hκ₁ hu.1.1, fun u => (NB (f u)).comp ((R u).comp (NA u)),
    hNB'.comp hG'o ((hR.mono hG'o fun u hu => hu.1.1).comp hG'o
      (hNA.mono hG'o fun u hu => hu.1.2)), fun u hu hc F w hF hw => ?_⟩
  have H := (hr a ha.1 har u.2 (hs₂ u hu.1.2)).2.1
  have H' := (hr a ha.1 har (f u).2 (hs₃ _ hu.2.2)).2.1
  have f1 := (HA u hu.1.2 H).1 F w hF hw
  have hν : IsAntiOff jStd sphere3 ncMU (p1bvtNA H F) :=
    p1bvtNA_anti (π := p1bx6Par a) (l := fun _ => 1) H hF
  have h2 := p1bx7F_anti (g := g) (Ω := Ω) (D := D (κ u)) (ξ := p1bxXi a (ηe u.2))
    (ξ' := p1bxXi a (ηe (f u).2)) (hhol _ (hκ₁ hu.1.1)) H'.hS (fun y h0 => by
      rw [p1bx8_base_ex H, p1bx8_base_ex H']; exact hc y h0) hν
  have f2 := HR u hu.1.1 _ _ h2 f1
  have f3 := (HB (f u) hu.2.2 H').2 _ _ h2 f2
  rw [p1bx8_NB H', p1bx8_mid H H' hc F] at f3
  exact f3

end Far

end GWMemoir

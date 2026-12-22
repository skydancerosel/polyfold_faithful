import GWMemoir.P1OrjL5

/-!
# The bundle over a chart near a glued point and the bundle over the model at a smooth centre

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.8 (pp. 14–15),
Lemma 3.17, for the target `S²`; the book, §2.6 (strong bundle isomorphisms).

* `p1ollCat`, `p1ollUni`: an M-polyfold as a uniformizer with trivial group;
* **`p1oll_locIso`**: near a glued point the bundle `K → O` of a nodal chart is isomorphic to the
  strong bundle over the small sections at a smooth centre `C`; a vector and its image represent
  the same form along the stable map.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.CylinderSobolev
open GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-- The smooth diffeomorphisms of `S²`. -/
local notation "S2D" => Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞

/-! ## 1. An M-polyfold as a uniformizer -/

section Uni

variable {X : Type 1} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)

/-- The trivial action. -/
abbrev p1ollAct (X : Type 1) : MulAction PUnit.{2} X where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The category with objects `X` and the identities as morphisms. -/
abbrev p1ollCat (X : Type 1) : GroupoidalCategory.{1} :=
  letI := p1ollAct X
  GroupoidalCategory.translation PUnit.{2} X

/-- **The M-polyfold `X` as a uniformizer.** -/
def p1ollUni : (p1ollCat X).Uniformizer :=
  letI := p1ollAct X
  letI : TopologicalSpace PUnit.{2} := ⊥
  haveI : DiscreteTopology PUnit.{2} := ⟨rfl⟩
  { O := X
    P := P
    G := PUnit.{2}
    smooth_smul := fun _ => MPolyfold.isScSmoothMap_id
    functor := GroupoidFunctor.id _
    injective_obj := injective_id
    full := (GroupoidFunctor.full_iff _).2 fun _ _ ψ hs ht => ⟨ψ, hs, ht, rfl⟩
    faithful := (GroupoidFunctor.faithful_iff _).2 fun _ _ _ _ h => h }

end Uni

/-! ## 2. The bundle isomorphism -/

section Iso

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (DB : P1BgBase O Φ) {d : ℝ}
  {ob : ULift.{1} O → StableMap omS2 3 3 d}
  {Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop}
  {χ : S2D} {p : p1Conf3} {A' : SectionAtlas (E := E2) sphere3 ncMU}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **The bundle isomorphism near a glued point.** -/
theorem p1oll_locIso (hχ : P1BvgHol χ) {hA' : DiscsInCharts A'} {C : P1ggCentre} {R : ℝ}
    (hR : 0 < R) {x : ULift.{1} O} {τ : ULift.{1} O → p1ggcO C.W R}
    {σ : p1ggcO C.W R → ULift.{1} O} {Wb : Set (ULift.{1} O)} (hxW : x ∈ Wb)
    (hτ : (saUPolyR hO o₀).IsScDiffeoOn (p1ggcPoly C.W hR) τ σ Wb (τ '' Wb))
    (hrep : ∀ y ∈ Wb, p1ggcRep C R (ob y) (τ y))
    (hex : ∀ y v, ∃ ζ, Rp y v ζ) (huq : ∀ y v w ζ, Rp y v ζ → Rp y w ζ → v = w)
    (hS : P1ollSec ob χ p A' δs h0s hmonos x)
    (h1 : P1bvgOut Φ ob Rp χ p hA' δs h0s hmonos x)
    (h2 : P1bvgIn Φ ob Rp χ p hA' δs h0s hmonos x) :
    ∃ (U : Set (ULift.{1} O)) (Λ : StrongBundle.LocalIso (p1bgBundle hO o₀ DB) (p1olbBun C hR)
      U (τ '' U)), IsOpen U ∧ x ∈ U ∧ U ⊆ Wb ∧ Λ.ϕ = τ ∧
      ∀ (k : P1bgY (O := O) Φ), p1bgP Φ k ∈ U → ∀ (v : p1fLU Φ (p1bgP Φ k).down.1.1)
        (ζ : Form E2 (ob (p1bgP Φ k)).dom), v.1.down = k.down.1.2 → Rp (p1bgP Φ k) v ζ →
        P1ollMod C (τ (p1bgP Φ k)).down.1 (p1olbCo (Λ.Φ k)) (ob (p1bgP Φ k)) ζ := by
  classical
  obtain ⟨G, Ao, Bo, hG, hxG, hGW, hAo, hBo, H⟩ := p1oll_half hχ (hA' := hA')
    hτ.isOpen_source hxW hrep hS h1 h2
  obtain ⟨A₁, hA₁, hAA⟩ := hAo.ex
  obtain ⟨B₁, hB₁, hBB⟩ := hBo.ex
  have hc : Continuous fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set U : Set (ULift.{1} O) := Wb ∩ {y | y.down.1 ∈ G} with hU
  have hUo : IsOpen U := hτ.isOpen_source.inter (hG.preimage hc)
  have hUW : U ⊆ Wb := inter_subset_left
  have hr : (saUPolyR hO o₀).IsScDiffeoOn (p1ggcPoly C.W hR) τ σ U (τ '' U) := by
    have h := hτ.restrict hUo hUW
    rw [h.image_eq]; exact h
  -- the form of a vector of the fibre
  have hBK : ∀ y : ULift.{1} O, y.down.1 ∈ G → ∀ w,
      Φ.P y.down.1.1 0 (Bo y.down.1 w) = Bo y.down.1 w := fun y hy w => by
    obtain ⟨ζ, hζ⟩ := p1oll_mod_exists (hrep y (hGW y hy)) w
    exact ((H y hy).2 w ζ hζ).1
  have hBA : ∀ y ∈ U, ∀ ζ, Φ.P y.down.1.1 0 ζ = ζ → Bo y.down.1 (Ao y.down.1 ζ) = ζ :=
    fun y hy ζ hζ => by
      let v : p1fLU Φ y.down.1.1 := ⟨⟨ζ⟩, (p1f_mem_LU Φ).2 hζ⟩
      obtain ⟨ϖ, hϖ⟩ := hex y v
      have h3 := (H y hy.2).2 _ ϖ ((H y hy.2).1 v ϖ hϖ)
      let v' : p1fLU Φ y.down.1.1 := ⟨⟨Bo y.down.1 (Ao y.down.1 ζ)⟩, (p1f_mem_LU Φ).2 h3.1⟩
      exact congrArg (fun q : p1fLU Φ y.down.1.1 => q.1.down) (huq y v' v ϖ (h3.2 v' rfl) hϖ)
  have hAB : ∀ y ∈ U, ∀ w, Ao y.down.1 (Bo y.down.1 w) = w := fun y hy w => by
    obtain ⟨ζ, hζ⟩ := p1oll_mod_exists (hrep y (hUW hy)) w
    have h3 := (H y hy.2).2 w ζ hζ
    let v : p1fLU Φ y.down.1.1 := ⟨⟨Bo y.down.1 w⟩, (p1f_mem_LU Φ).2 h3.1⟩
    exact ((H y hy.2).1 v ζ (h3.2 v rfl)).uniq hζ
  have hdG : IsScDomain ((parDom V W).prod (p1olbFb C)) (G ×ˢ univ) := P1BvFib.dom hG
  let B : (parDom V W) 0 × (p1olbFb C) 0 → Φ.X 0 := fun q => if q.1 ∈ G then Bo q.1 q.2 else 0
  have hBe : ∀ u ∈ G, ∀ w, B (u, w) = Bo u w := fun u hu w => if_pos hu
  have hfib : P1BtFibPart (p1bgBundle hO o₀ DB) (cpB (p1ollUni (p1ggcPoly C.W hR)) C.W (p1olbFb C))
      (p1bt4Fwd (p1ollUni (p1ggcPoly C.W hR)) C.W (p1olbFb C) τ fun q => Ao q.1 q.2)
      U (τ '' U) :=
    p1bt4_fibPart hO o₀ DB (Ψ := p1ollUni (p1ggcPoly C.W hR)) (τ := τ) (σ := σ) hr hG
      (fun y hy => hy.2) hAo.sm hA₁ hAA (B := B)
      (fun u hu w => by
        by_cases hu' : u ∈ G
        · rw [hBe u hu']; exact hBK ⟨⟨u, hu⟩⟩ hu' w
        · change Φ.P u.1 0 (if u ∈ G then _ else _) = if u ∈ G then _ else _
          rw [if_neg hu', map_zero])
      (hBo.sm.congr hdG fun q hq => (hBe q.1 hq.1 q.2).symm) hB₁
      (fun u hu w => (hBB u hu w).trans (hBe u hu _).symm)
      (fun y hy ζ hζ => (hBe _ hy.2 _).trans (hBA y hy ζ hζ))
      (fun y hy w => (congrArg (Ao y.down.1) (hBe _ hy.2 w)).trans (hAB y hy w))
  obtain ⟨⟨Ψ, hΨ⟩, Φ₁, Ψ₁, hΦ₁, hd⟩ := hfib
  let Λ : StrongBundle.LocalIso (p1bgBundle hO o₀ DB) (p1olbBun C hR) U (τ '' U) :=
    { ϕ := τ
      g := σ
      Φ := fun k => p1olbMk (τ (p1bgP Φ k)) (Ao k.down.1.1 k.down.1.2)
      Ψ := Ψ
      Φ₁ := Φ₁
      Ψ₁ := Ψ₁
      base := hr
      zero := hΨ
      one := hd
      covers := fun _ _ => rfl
      oneVal_Φ₁ := hΦ₁
      fiber_linear := fun y z hy hz => by
        subst hz
        have hl := isLinearMap_p1bgFib Φ y
        have hk : ∀ k : p1bgP (O := O) Φ ⁻¹' {y}, k.1.down.1.1 = y.down.1 := fun k =>
          congrArg (fun z : ULift.{1} O => z.down.1) k.2
        have hext : ∀ a b : p1olbP C.W (p1olbFb C) R ⁻¹' {τ y}, p1olbCo a.1 = p1olbCo b.1 → a = b :=
          fun a b h => Subtype.ext (p1olbK_ext (a.2.trans b.2.symm) h)
        refine ⟨fun a b => hext _ _ ?_, fun c a => hext _ _ ?_⟩
        · change Ao (a + b).1.down.1.1 (a + b).1.down.1.2 =
            Ao a.1.down.1.1 a.1.down.1.2 + Ao b.1.down.1.1 b.1.down.1.2
          rw [hk, hk, hk, ← map_add]
          exact congrArg _ (hl.map_add a b)
        · change Ao (c • a).1.down.1.1 (c • a).1.down.1.2 = c • Ao a.1.down.1.1 a.1.down.1.2
          rw [hk, hk, ← map_smul]
          exact congrArg _ (hl.map_smul c a) }
  refine ⟨U, Λ, hUo, ⟨hxW, hxG⟩, hUW, rfl, fun k hk v ζ hv hR' => ?_⟩
  have h3 := (H (p1bgP Φ k) hk.2).1 v ζ hR'
  rw [hv] at h3
  exact h3

end Iso

end GWMemoir

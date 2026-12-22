import GWMemoir.P1BunT16
import GWMemoir.P1BunT17
import GWMemoir.P1NN34

/-!
# Families of fibre maps with their `[1]`-parts: closure properties

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and §4 (pp. 101–121): the fibre part of a strong bundle map over a set `G` of
parameters `u = (a, x) ∈ V ⊕ W`.

`P1BvFib G A`: the maps `A(u) : X₀ → Y₀`, linear and continuous, are together sc-smooth on
`G × X`, and their restrictions `A₁` to the level `1` are sc-smooth on `G × X¹` with values in `Y¹`.
This is what `P1Bu1Loc` (`GWMemoir.P1BunT16`) asks for the two directions.

* `P1BvFib.op`: an sc-operator; `P1BvFib.fam`: a family in `IsScFam n` for all `n` in `a`;
* `P1BvFib.coef`: the multiplication by coefficients (`p1buC_clm`) at an sc-smooth argument
  `u ↦ m(u)`;
* `P1BvFib.comp`, `P1BvFib.add`, `P1BvFib.congr`, `P1BvFib.mono`;
* **`p1bv_loc`**: two such families give `P1Bu1Loc`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {X Y Z : ScBanach}

/-- **Fibre maps `A(u) : X₀ → Y₀` over `G`, sc-smooth with their `[1]`-parts.** -/
structure P1BvFib (G : Set ((parDom V W) 0)) (A : (parDom V W) 0 → X 0 →L[ℝ] Y 0) : Prop where
  sm : IsScSmooth (E := (parDom V W).prod X) (F := Y) (G ×ˢ univ) (fun p => A p.1 p.2)
  ex : ∃ A₁ : (parDom V W) 0 × X 1 → Y 1,
    IsScSmooth (E := (parDom V W).prod X.shift) (F := Y.shift) (G ×ˢ univ) A₁ ∧
      ∀ u ∈ G, ∀ ζ, Y.toBase 1 (A₁ (u, ζ)) = A u (X.toBase 1 ζ)

namespace P1BvFib

variable {G : Set ((parDom V W) 0)}

lemma dom (hG : IsOpen G) : IsScDomain ((parDom V W).prod X) (G ×ˢ univ) :=
  (p1bt4_relOpen hG).isScDomain

/-- Pairing with the parameter. -/
lemma pair (hG : IsOpen G) {f : ((parDom V W).prod X) 0 → Y 0}
    (hf : IsScSmooth (E := (parDom V W).prod X) (F := Y) (G ×ˢ univ) f) :
    IsScSmooth (E := (parDom V W).prod X) (F := (parDom V W).prod Y) (G ×ˢ univ)
      fun p => (p.1, f p) :=
  (((parDom V W).prodFstOp X).isScSmooth (dom hG)).scPair (dom hG) hf

/-- **Composition.** -/
theorem comp (hG : IsOpen G) {A : (parDom V W) 0 → X 0 →L[ℝ] Y 0}
    {B : (parDom V W) 0 → Y 0 →L[ℝ] Z 0} (hB : P1BvFib G B) (hA : P1BvFib G A) :
    P1BvFib G fun u => (B u).comp (A u) := by
  obtain ⟨A₁, hA₁, hAA⟩ := hA.ex
  obtain ⟨B₁, hB₁, hBB⟩ := hB.ex
  refine ⟨IsScSmooth.comp (dom hG) (dom hG) hB.sm (pair hG hA.sm) fun p hp => ⟨hp.1, mem_univ _⟩,
    fun p => B₁ (p.1, A₁ p),
    IsScSmooth.comp (dom hG) (dom hG) hB₁ (pair hG hA₁) fun p hp => ⟨hp.1, mem_univ _⟩,
    fun u hu ζ => ?_⟩
  change Z.toBase 1 (B₁ (u, A₁ (u, ζ))) = B u (A u (X.toBase 1 ζ))
  rw [hBB u hu, hAA u hu]

/-- **Sum.** -/
theorem add (hG : IsOpen G) {A B : (parDom V W) 0 → X 0 →L[ℝ] Y 0} (hA : P1BvFib G A)
    (hB : P1BvFib G B) : P1BvFib G fun u => A u + B u := by
  obtain ⟨A₁, hA₁, hAA⟩ := hA.ex
  obtain ⟨B₁, hB₁, hBB⟩ := hB.ex
  refine ⟨hA.sm.add (dom hG) hB.sm, fun p => A₁ p + B₁ p, hA₁.add (dom hG) hB₁, fun u hu ζ => ?_⟩
  refine (map_add (Y.toBase 1) _ _).trans ?_
  rw [hAA u hu, hBB u hu]
  rfl

/-- **An sc-operator.** -/
theorem op (hG : IsOpen G) (T : ScOperator X Y) :
    P1BvFib G fun _ : (parDom V W) 0 => (T 0 : X 0 →L[ℝ] Y 0) := by
  refine ⟨(T.comp ((parDom V W).prodSndOp X)).isScSmooth (dom hG), fun p => T 1 p.2,
    (T.shift.comp ((parDom V W).prodSndOp X.shift)).isScSmooth (dom hG), fun u _ ζ => ?_⟩
  exact T.toBase_comm 1 ζ

/-- **A family in the class `IsScFam n` for all `n`** in the first parameter. -/
theorem fam (hG : IsOpen G) {B : Set V} (hB : IsOpen B) {T : V → ScOperator X Y}
    (hT : ∀ n, IsScFam n V X Y B T) (hGB : ∀ u ∈ G, u.1 ∈ B) :
    P1BvFib G fun u : (parDom V W) 0 => (T u.1 0 : X 0 →L[ℝ] Y 0) := by
  have key : ∀ {X' Y' : ScBanach} {T' : V → ScOperator X' Y'}, (∀ n, IsScFam n V X' Y' B T') →
      IsScSmooth (E := (parDom V W).prod X') (F := Y') (G ×ˢ univ)
        (fun p => T' p.1.1 0 p.2) := by
    intro X' Y' T' hT'
    have h1 : IsScSmooth (famDom X' B) (famMap T') := fun n => (hT' n).isSck hB
    have hd : IsScDomain ((ScBanach.const V).prod X') (famDom X' B) := by
      have : IsOpen (famDom X' B) := hB.preimage continuous_fst
      exact (relOpen_of_isOpen this).isScDomain
    have h2 : IsScSmooth (E := (parDom V W).prod X') (F := (ScBanach.const V).prod X')
        (G ×ˢ univ) fun p => (p.1.1, p.2) :=
      ((((ScBanach.const V).prodFstOp W).comp ((parDom V W).prodFstOp X')).isScSmooth
        (dom hG)).scPair (dom hG) (((parDom V W).prodSndOp X').isScSmooth (dom hG))
    exact IsScSmooth.comp (dom hG) hd h1 h2 fun p hp => hGB _ hp.1
  refine ⟨key hT, fun p => T p.1.1 1 p.2, key fun n => (hT n).shift, fun u _ ζ => ?_⟩
  exact (T u.1).toBase_comm 1 ζ

theorem congr (hG : IsOpen G) {A B : (parDom V W) 0 → X 0 →L[ℝ] Y 0} (hA : P1BvFib G A)
    (h : ∀ u ∈ G, A u = B u) : P1BvFib G B := by
  obtain ⟨A₁, hA₁, hAA⟩ := hA.ex
  refine ⟨hA.sm.congr (dom hG) fun p hp => ?_, A₁, hA₁, fun u hu ζ => ?_⟩
  · rw [h p.1 hp.1]
  · rw [hAA u hu, h u hu]

theorem mono {G' : Set ((parDom V W) 0)} (hG' : IsOpen G') (hs : G' ⊆ G)
    {A : (parDom V W) 0 → X 0 →L[ℝ] Y 0} (hA : P1BvFib G A) : P1BvFib G' A := by
  obtain ⟨A₁, hA₁, hAA⟩ := hA.ex
  exact ⟨hA.sm.of_subset (dom hG') (prod_mono hs subset_rfl), A₁,
    hA₁.of_subset (dom hG') (prod_mono hs subset_rfl), fun u hu => hAA u (hs hu)⟩

section Coef

variable {E' E'' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup E''] [InnerProductSpace ℝ E''] [FiniteDimensional ℝ E'']
  {A : SectionAtlas (E := E2) sphere3 ncMU} {d : ℕ}
  (g : P1Bu1Coef A d (Module.finrank ℝ E'') (Module.finrank ℝ E'))
  (hA : DiscsInCharts A) (Gl : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Multiplication by coefficients** at an sc-smooth argument `m(u) = (λ(u), ξ(u))`. -/
theorem coef (hG : IsOpen G) {m : (parDom V W) 0 → (p1buCX A d δ h0 hmono) 0}
    (hm : IsScSmooth (E := parDom V W) (F := p1buCX A d δ h0 hmono) G m) :
    P1BvFib (X := fibreBlocks (p1nsCst E' A) δ h0 hmono)
      (Y := fibreBlocks (p1nsCst E'' A) δ h0 hmono) G
      fun u => p1buC_clm g hA Gl δ h0 hmono (m u) := by
  have hGd : IsScDomain (parDom V W) G := (relOpen_of_isOpen hG).isScDomain
  have key : ∀ {X' : ScBanach}, IsScSmooth (E := (parDom V W).prod X')
      (F := (p1buCX A d δ h0 hmono).prod X') (G ×ˢ univ) fun p => (m p.1, p.2) := fun {X'} =>
    (IsScSmooth.comp (dom hG) hGd hm (((parDom V W).prodFstOp X').isScSmooth (dom hG))
      fun p hp => hp.1).scPair (dom hG) (((parDom V W).prodSndOp X').isScSmooth (dom hG))
  refine ⟨?_, fun p => p1buC_F₁ g hA Gl δ h0 hmono (m p.1, p.2), ?_, fun u _ ζ => ?_⟩
  · refine (IsScSmooth.comp (dom hG) (isScDomain_univ _) (p1buC_F_isScSmooth g hA Gl δ h0 hmono)
      key (mapsTo_univ _ _)).congr (dom hG) fun p _ => ?_
    exact (p1buC_clm_apply g hA Gl δ h0 hmono (m p.1) p.2).symm
  · exact IsScSmooth.comp (dom hG) (isScDomain_univ _) (p1buC_F₁_isScSmooth g hA Gl δ h0 hmono)
      key (mapsTo_univ _ _)
  · refine (p1buC_F₁_base g hA Gl δ h0 hmono (m u) ζ).trans ?_
    exact (p1buC_clm_apply g hA Gl δ h0 hmono (m u) _).symm

end Coef

end P1BvFib

/-- **Two families of fibre maps give the local data `P1Bu1Loc`.** -/
theorem p1bv_loc {Φ : P1FibFam V} {F : ScBanach} {G : Set ((parDom V W) 0)}
    {A : (parDom V W) 0 → Φ.X 0 →L[ℝ] F 0} {B : (parDom V W) 0 → F 0 →L[ℝ] Φ.X 0}
    (hA : P1BvFib G A) (hB : P1BvFib G B) :
    ∃ D : P1Bu1Loc Φ F (W := W) G, D.A = A ∧ D.B = B := by
  obtain ⟨A₁, hA₁, hAA⟩ := hA.ex
  obtain ⟨B₁, hB₁, hBB⟩ := hB.ex
  exact ⟨⟨A, B, A₁, B₁, hA.sm, hA₁, hAA, hB.sm, hB₁, hBB⟩, rfl, rfl⟩

end GWMemoir

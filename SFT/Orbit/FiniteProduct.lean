import SFT.Orbit.Imprinting
import Polyfold.Chapter6.Discrete

/-!
Fish–Hofer, *Polyfold and SFT Notes II* (arXiv 1808.04939), §3.6.4: products over a finite set of periodic orbits.

# Finite products of M-polyfolds and of submersive maps

* `SFT.ofHomeomorph P e`: the M-polyfold structure transported along a homeomorphism `e : X ≃ₜ Y`.
* `SFT.piPolyfold P`: the product M-polyfold structure on `∀ i, X i` for a finite family `P i`, built from binary products.
  `SFT.isScSmoothMap_eval`: the projections are sc-smooth; `SFT.isScSmoothOn_pi_iff`: a map into the product is sc-smooth
  iff its components are.  This determines the structure (`SFT.piPolyfold_unique`).
* `SFT.IsSubmersive.piMap`: **a finite product of submersive maps is submersive** (used in §3.6.4 without comment), with
  the retraction whose components are `ρ̄_i(x_i, y_i)`.
* `SFT.IsSubmersive.isSubmersive_fibredProduct`: `X ₚ×_q Z → Y` is submersive for submersive `p` and `q`.
-/

set_option autoImplicit false

open Set Filter Topology Function
open Polyfold Polyfold.MPolyfold

noncomputable section

namespace SFT

universe u v w

/-! ### Transport along homeomorphisms -/

section Transport

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (P : MPolyfold X)
  {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] (e : X ≃ₜ Y)

omit [T2Space Y] [ParacompactSpace Y] in
/-- A homeomorphism is an imprinting, with the global section `e⁻¹`. -/
theorem isImprinting_homeomorph : IsImprinting P e where
  isQuotientMap := e.isQuotientMap
  metrizable := have := P.metrizableSpace; e.symm.isEmbedding.metrizableSpace
  exists_coretraction y := ⟨univ, e.symm, mem_univ y, isOpen_univ, fun y _ => e.apply_symm_apply y,
    IsScSmoothOn.congr isScSmoothMap_id fun x _ => (e.symm_apply_apply x).symm⟩

/-- The M-polyfold structure on `Y` transported along `e : X ≃ₜ Y`. -/
def ofHomeomorph : MPolyfold Y := (isImprinting_homeomorph P e).toMPolyfold

theorem isScSmoothMap_ofHomeomorph : P.IsScSmoothMap (ofHomeomorph P e) e :=
  (isImprinting_homeomorph P e).isScSmoothMap

theorem isScSmoothMap_ofHomeomorph_symm : (ofHomeomorph P e).IsScSmoothMap P e.symm :=
  (isImprinting_homeomorph P e).isImprintedStructure.isScSmoothMap_iff.2
    (IsScSmoothOn.congr isScSmoothMap_id fun x _ => (e.symm_apply_apply x).symm)

end Transport

/-! ### Finite products -/

section FinProd

/-- A finite product of M-polyfolds is metrizable, hence paracompact. -/
theorem paracompactSpace_pi {ι : Type*} [Finite ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, ParacompactSpace (X i)] (P : ∀ i, MPolyfold (X i)) :
    ParacompactSpace (∀ i, X i) := by
  have := Fintype.ofFinite ι
  have : ∀ i, TopologicalSpace.MetrizableSpace (X i) := fun i => (P i).metrizableSpace
  exact paracompactSpace_of_metrizableSpace (∀ i, X i)

/-- `(x₀, (x₁, …, x_n)) ↦ (x₀, …, x_n)`. -/
def finConsHomeomorph {n : ℕ} (X : Fin (n + 1) → Type u) [∀ i, TopologicalSpace (X i)] :
    (X 0 × ∀ i : Fin n, X i.succ) ≃ₜ ∀ i, X i where
  toEquiv := Fin.consEquiv X
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun j => continuous_apply j.succ)

/-- The product structure over `Fin n`, by recursion on `n`. -/
def finPolyfold : (n : ℕ) → (X : Fin n → Type u) → [∀ i, TopologicalSpace (X i)] → [∀ i, T2Space (X i)] →
    [∀ i, ParacompactSpace (X i)] → [ParacompactSpace (∀ i, X i)] → (∀ i, MPolyfold (X i)) → MPolyfold (∀ i, X i)
  | 0, X, _, _, _, _, _ => discretePolyfold (∀ i : Fin 0, X i)
  | n + 1, X, _, _, _, _, P =>
    have _ : ParacompactSpace (∀ i : Fin n, X i.succ) := paracompactSpace_pi fun i => P i.succ
    have _ : ParacompactSpace (X 0 × ∀ i : Fin n, X i.succ) :=
      paracompactSpace_prod (P 0) (finPolyfold n (fun i => X i.succ) fun i => P i.succ)
    ofHomeomorph ((P 0).prod (finPolyfold n (fun i => X i.succ) fun i => P i.succ)) (finConsHomeomorph X)

theorem isScSmoothMap_eval_fin : ∀ (n : ℕ) (X : Fin n → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, ParacompactSpace (X i)] [ParacompactSpace (∀ i, X i)]
    (P : ∀ i, MPolyfold (X i)) (i : Fin n), (finPolyfold n X P).IsScSmoothMap (P i) fun x => x i
  | 0, _, _, _, _, _, _, i => i.elim0
  | n + 1, X, _, _, _, _, P, i => by
    have h1 : ParacompactSpace (∀ i : Fin n, X i.succ) := paracompactSpace_pi fun i => P i.succ
    have h2 : ParacompactSpace (X 0 × ∀ i : Fin n, X i.succ) :=
      paracompactSpace_prod (P 0) (finPolyfold n (fun i => X i.succ) fun i => P i.succ)
    have hs := isScSmoothMap_ofHomeomorph_symm
      ((P 0).prod (finPolyfold n (fun i => X i.succ) fun i => P i.succ)) (finConsHomeomorph X)
    refine Fin.cases ?_ (fun j => ?_) i
    · exact IsScSmoothOn.comp (isScSmoothMap_fst (P 0) _) hs (mapsTo_univ _ _)
    · exact IsScSmoothOn.comp (isScSmoothMap_eval_fin n (fun i => X i.succ) (fun i => P i.succ) j)
        (IsScSmoothOn.comp (isScSmoothMap_snd (P 0) _) hs (mapsTo_univ _ _)) (mapsTo_univ _ _)

theorem isScSmoothOn_fin {W : Type w} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {R : MPolyfold W}
    {U : Set W} (hU : IsOpen U) : ∀ (n : ℕ) (X : Fin n → Type u) [∀ i, TopologicalSpace (X i)]
    [∀ i, T2Space (X i)] [∀ i, ParacompactSpace (X i)] [ParacompactSpace (∀ i, X i)]
    (P : ∀ i, MPolyfold (X i)) (f : W → ∀ i, X i), (∀ i, R.IsScSmoothOn (P i) (fun w => f w i) U) →
      R.IsScSmoothOn (finPolyfold n X P) f U
  | 0, X, _, _, _, _, P, f, _ => by
    refine (isScSmoothOn_const (x := fun i : Fin 0 => i.elim0) ?_ hU).congr fun w _ => Subsingleton.elim _ _
    change _ ∈ (discretePolyfold (∀ i : Fin 0, X i)).smoothSet
    rw [discretePolyfold_smoothSet]; exact mem_univ _
  | n + 1, X, _, _, _, _, P, f, hf => by
    have h1 : ParacompactSpace (∀ i : Fin n, X i.succ) := paracompactSpace_pi fun i => P i.succ
    have h2 : ParacompactSpace (X 0 × ∀ i : Fin n, X i.succ) :=
      paracompactSpace_prod (P 0) (finPolyfold n (fun i => X i.succ) fun i => P i.succ)
    refine (IsScSmoothOn.comp (isScSmoothMap_ofHomeomorph
      ((P 0).prod (finPolyfold n (fun i => X i.succ) fun i => P i.succ)) (finConsHomeomorph X))
        (IsScSmoothOn.prodMk (hf 0) (isScSmoothOn_fin hU n (fun i => X i.succ) (fun i => P i.succ)
          (fun w i => f w i.succ) fun i => hf i.succ)) (mapsTo_univ _ _)).congr fun w _ => ?_
    exact Fin.cons_self_tail (f w)

end FinProd

section Pi

variable {ι : Type*} [Finite ι] {X : ι → Type u} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
  [∀ i, ParacompactSpace (X i)] [ParacompactSpace (∀ i, X i)] (P : ∀ i, MPolyfold (X i))

/-- **The product of a finite family of M-polyfolds.** -/
def piPolyfold : MPolyfold (∀ i, X i) :=
  have : ParacompactSpace (∀ k, X ((Finite.equivFin ι).symm k)) := paracompactSpace_pi fun _ => P _
  ofHomeomorph (finPolyfold (Nat.card ι) (fun k => X ((Finite.equivFin ι).symm k)) fun _ => P _)
    (Homeomorph.piCongrLeft (Y := X) (Finite.equivFin ι).symm)

/-- The projections of a product are sc-smooth. -/
theorem isScSmoothMap_eval (i : ι) : (piPolyfold P).IsScSmoothMap (P i) fun x => x i := by
  have : ParacompactSpace (∀ k, X ((Finite.equivFin ι).symm k)) := paracompactSpace_pi fun k => P _
  obtain ⟨k, rfl⟩ := (Finite.equivFin ι).symm.surjective i
  exact IsScSmoothOn.comp (isScSmoothMap_eval_fin _ _ (fun k => P ((Finite.equivFin ι).symm k)) k)
    (isScSmoothMap_ofHomeomorph_symm _ (Homeomorph.piCongrLeft (Y := X) (Finite.equivFin ι).symm))
      (mapsTo_univ _ _)

variable {P} {W : Type*} [TopologicalSpace W] [T2Space W] [ParacompactSpace W] {R : MPolyfold W}

/-- **A map into a finite product is sc-smooth iff its components are.** -/
theorem isScSmoothOn_pi_iff {f : W → ∀ i, X i} {U : Set W} (hU : IsOpen U) :
    R.IsScSmoothOn (piPolyfold P) f U ↔ ∀ i, R.IsScSmoothOn (P i) (fun w => f w i) U := by
  refine ⟨fun hf i => IsScSmoothOn.comp (isScSmoothMap_eval P i) hf (mapsTo_univ _ _), fun hf => ?_⟩
  have : ParacompactSpace (∀ k, X ((Finite.equivFin ι).symm k)) := paracompactSpace_pi fun k => P _
  refine (IsScSmoothOn.comp (isScSmoothMap_ofHomeomorph _
    (Homeomorph.piCongrLeft (Y := X) (Finite.equivFin ι).symm)) (isScSmoothOn_fin hU _ _
      (fun k => P ((Finite.equivFin ι).symm k)) (fun w k => f w ((Finite.equivFin ι).symm k))
        fun k => hf _) (mapsTo_univ _ _)).congr fun w _ => ?_
  exact (Homeomorph.piCongrLeft (Y := X) (Finite.equivFin ι).symm).apply_symm_apply (f w)

/-- The projections and the mapping property (for the structures on the product itself) determine the product
structure. -/
theorem piPolyfold_unique {S : MPolyfold (∀ i, X i)} (h1 : ∀ i, S.IsScSmoothMap (P i) fun x => x i)
    (h2 : ∀ R : MPolyfold (∀ i, X i), (∀ i, R.IsScSmoothMap (P i) fun x => x i) → R.IsScSmoothMap S id) :
    S.atlas.Equiv (piPolyfold P).atlas :=
  atlas_equiv_of_isScSmoothMap_id ((isScSmoothOn_pi_iff isOpen_univ).2 h1) (h2 _ (isScSmoothMap_eval P))

/-- **Finite products of submersive maps are submersive.** -/
theorem IsSubmersive.piMap {Y : ι → Type v} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
    [∀ i, ParacompactSpace (Y i)] [ParacompactSpace (∀ i, Y i)] {Q : ∀ i, MPolyfold (Y i)}
    [∀ i, ParacompactSpace (X i × Y i)] [ParacompactSpace ((∀ i, X i) × ∀ i, Y i)] {p : ∀ i, X i → Y i}
    (h : ∀ i, IsSubmersive (P i) (Q i) (p i)) :
    IsSubmersive (piPolyfold P) (piPolyfold Q) (Pi.map p) := by
  refine IsSubmersive.of_rhoBar ((isScSmoothOn_pi_iff isOpen_univ).2 fun i =>
    IsScSmoothOn.comp (h i).isScSmoothMap (isScSmoothMap_eval P i) (mapsTo_univ _ _))
    (Function.Surjective.piMap fun i => (h i).surjective) fun x₀ => ?_
  choose 𝒰 r ho hx hs hm hpr hfix using fun i => (h i).exists_rhoBar (x₀ i)
  have hWo : IsOpen (⋂ i, (fun q : (∀ i, X i) × ∀ i, Y i => (q.1 i, q.2 i)) ⁻¹' 𝒰 i) :=
    isOpen_iInter_of_finite fun i => (ho i).preimage (by fun_prop)
  have hev : ∀ i, ((piPolyfold P).prod (piPolyfold Q)).IsScSmoothMap ((P i).prod (Q i))
      fun q : (∀ i, X i) × ∀ i, Y i => (q.1 i, q.2 i) := fun i =>
    IsScSmoothOn.prodMk (IsScSmoothOn.comp (isScSmoothMap_eval P i) (isScSmoothMap_fst _ _) (mapsTo_univ _ _))
      (IsScSmoothOn.comp (isScSmoothMap_eval Q i) (isScSmoothMap_snd _ _) (mapsTo_univ _ _))
  refine ⟨_, fun q i => r i (q.1 i, q.2 i), hWo, mem_iInter.2 hx, ?_, fun q hq => mem_iInter.2 fun i =>
    hm i _ (mem_iInter.1 hq i), fun q hq => funext fun i => hpr i _ (mem_iInter.1 hq i),
    fun x hx => funext fun i => hfix i _ (mem_iInter.1 hx i)⟩
  exact (isScSmoothOn_pi_iff hWo).2 fun i => IsScSmoothOn.comp (hs i) ((hev i).mono hWo (subset_univ _))
    fun q hq => mem_iInter.1 hq i

end Pi

/-- For submersive maps `p : X → Y` and `q : Z → Y` the map `X ₚ×_q Z → Y` is submersive. -/
theorem IsSubmersive.isSubmersive_fibredProduct {X : Type*} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    {P : MPolyfold X} {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {Q : MPolyfold Y}
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] [ParacompactSpace Z] {S : MPolyfold Z}
    [ParacompactSpace (X × Y)] [ParacompactSpace (X × Z)] [ParacompactSpace (Z × Y)] {p : X → Y} {q : Z → Y}
    [ParacompactSpace (fibredProduct p q)] [ParacompactSpace (fibredProduct p q × Z)]
    [ParacompactSpace (fibredProduct p q × Y)] (hp : IsSubmersive P Q p) (hq : IsSubmersive S Q q)
    (hA : (P.prod S).IsSubMPolyfold (fibredProduct p q)) :
    IsSubmersive (subPolyfold hA) Q (fun a : fibredProduct p q => q (a : X × Z).2) :=
  hq.comp (hp.isSubmersive_fibredProduct_snd hq.isScSmoothMap hA)

end SFT

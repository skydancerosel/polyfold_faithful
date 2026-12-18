import GWMemoir.P1CSmTo5
import GWMemoir.GwIsoScOp
import GWMemoir.P1CptEtaC

/-!
# The corner charts and the smooth chart: block transfers between two atlases

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the norms of
`H^{3,δ₀}_c(S, u*TQ)` as finite sums of semi-norms) and Lemma 3.17 (p. 72), for the chart map
`τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The families of `GWMemoir.P1CSmTo4` consume sections of `twoSpheres` represented in an atlas with
the standard necks and the glueing charts; the sections of a corner chart live on the chain
`chain3` of three spheres.  The two readings `ζ₁ = (Γ η_A, η_B)`, `ζ₂ = (η_B ∘ r, η_C)` at the
two nodes are moved to `twoSpheres` by block operators between the atlases of two different
nodal surfaces.

* `p1csTrLvl`, **`p1csTr`**: the block operator `v ↦ (∑_t a_{o,t} · (v_t ∘ ψ_o))_o` on the
  discs (a change of disc charts `ψ_o` for every target disc, `ChartChange.op`) and
  `v ↦ (v_{π j})_j` on the necks, between the blocks of an atlas of a nodal surface `X` and those
  of an atlas of another nodal surface `X'`, as an sc-operator;
* **`p1csTr_isRep`**: it maps the representatives of `η` to those of `ζ` as soon as the local
  representatives of `ζ` are, disc by disc, `∑_t a_{o,t} · (rep_t(η) ∘ ψ_o)`, and neck by neck
  those of `η` at the neck `π j`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The block operator between two atlases -/

section Tr

variable {Q Q' : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold 𝓘(ℝ, E2) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace E2 Q'] [IsManifold 𝓘(ℝ, E2) ∞ Q']
  {m m' : ℕ} {X : NodalSurface m} {X' : NodalSurface m'} {u : X.S → Q} {u' : X'.S → Q'}
  (A : SectionAtlas (E := E2) X u) (A' : SectionAtlas (E := E2) X' u')
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (D : Fin A'.nd → ChartChange) (a : SIx A' → SIx A → ℝ × ℝ → ℝ)
  (hc : ∀ o t, ContDiff ℝ ∞ (a o t)) (hs : ∀ o t, tsupport (a o t) ⊆ (D o.1).K)
  (πn : Fin A'.nn → Fin A.nn)

/-- The disc block `o` of the transfer: `v ↦ ∑_t a_{o,t} · (v_t ∘ ψ_o)`. -/
def p1csTrBlock (n : ℕ) (o : SIx A') :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ t, ((D o.1).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hc o t) (hs o t)
      (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj t).comp (ContinuousLinearMap.fst ℝ _ _))

/-- **The transfer on level `n`**: the disc blocks `p1csTrBlock`, the neck blocks reindexed
by `π`. -/
def p1csTrLvl (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A' δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => p1csTrBlock A A' δ h0 hmono D a hc hs n o).prod
    (ContinuousLinearMap.pi fun o : Fin A'.nn × Fin (Module.finrank ℝ E2) =>
      (ContinuousLinearMap.proj (πn o.1, o.2)).comp (ContinuousLinearMap.snd ℝ _ _))

variable {A A' δ h0 hmono D a hc hs πn}

lemma val_p1csTrBlock (n : ℕ) (o : SIx A') (v : (blocks A δ h0 hmono) n) :
    H.val (p1csTrBlock A A' δ h0 hmono D a hc hs n o v) =
      ∑ t, (D o.1).compMul (a o t) (H.val (v.1 t)) := by
  rw [p1csTrBlock, _root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun t _ => ?_)
  exact ChartChange.val_op (hc o t) (hs o t) (Neck.δ_nonneg δ h0 hmono n) _

omit [IsManifold 𝓘(ℝ, E2) ∞ Q] in
lemma p1cs_neck_toBase (n : ℕ) (w : (blocks A δ h0 hmono) n)
    (jk : Fin A.nn × Fin (Module.finrank ℝ E2)) :
    ((blocks A δ h0 hmono).toBase n w).2 jk = (Neck.scCylC δ h0 hmono).toBase n (w.2 jk) := by
  have e1 := ScBanach.prod_toBase
    (finPiSc fun _ : Fin A.nd × Fin (Module.finrank ℝ E2) => Neck.scCyl δ h0 hmono)
    (finPiSc fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => Neck.scCylC δ h0 hmono) n w
  have e2 := finPiScale_toBase
    (fun _ : Fin A.nn × Fin (Module.finrank ℝ E2) => (Neck.scCylC δ h0 hmono).toScScale) n w.2
  change (((finPiSc _).prod (finPiSc _)).toBase n w).2 jk = _
  rw [e1]
  exact congrFun e2 jk

variable (A A' δ h0 hmono D a hc hs πn)

lemma p1cs_toBase_trLvl (n : ℕ) (w : (blocks A δ h0 hmono) n) :
    (blocks A' δ h0 hmono).toBase n (p1csTrLvl A A' δ h0 hmono D a hc hs πn n w) =
      p1csTrLvl A A' δ h0 hmono D a hc hs πn 0 ((blocks A δ h0 hmono).toBase n w) := by
  refine Prod.ext (funext fun o => ?_) (funext fun o => ?_)
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine (val_blocks_toBase n _ o).trans ?_
    change H.val (p1csTrBlock A A' δ h0 hmono D a hc hs n o w) =
      H.val (p1csTrBlock A A' δ h0 hmono D a hc hs 0 o ((blocks A δ h0 hmono).toBase n w))
    rw [val_p1csTrBlock, val_p1csTrBlock]
    exact Finset.sum_congr rfl fun t _ => by rw [val_blocks_toBase]
  · change ((blocks A' δ h0 hmono).toBase n (p1csTrLvl A A' δ h0 hmono D a hc hs πn n w)).2 o =
      ((blocks A δ h0 hmono).toBase n w).2 (πn o.1, o.2)
    rw [p1cs_neck_toBase]
    exact (p1cs_neck_toBase n w _).symm

/-- **The transfer as an sc-operator** from the blocks of `A` to those of `A'`. -/
def p1csTr : ScOperator (blocks A δ h0 hmono) (blocks A' δ h0 hmono) :=
  IsScOperator.toScOperator (T₀ := p1csTrLvl A A' δ h0 hmono D a hc hs πn 0)
    fun n => ⟨p1csTrLvl A A' δ h0 hmono D a hc hs πn n, p1cs_toBase_trLvl A A' δ h0 hmono D a hc hs
      πn n⟩

lemma p1csTr_zero :
    p1csTr A A' δ h0 hmono D a hc hs πn 0 = p1csTrLvl A A' δ h0 hmono D a hc hs πn 0 :=
  IsScOperator.toScOperator_zero _

variable {A A' δ h0 hmono D a hc hs πn}

/-- **The transfer maps the representatives of `η` to those of `ζ`** when, disc by disc, the
representative of `ζ` is `∑_t a_{o,t} · (rep_t(η) ∘ ψ_o)` and, neck by neck, the constant and
the representative of `ζ` are those of `η` at the neck `π j`. -/
theorem p1csTr_isRep {η : Section E2 X} {ζ : Section E2 X'} {v : (blocks A δ h0 hmono) 0}
    (hv : IsRep (A := A) η v)
    (hd : ∀ o : SIx A', ∀ p, discRep A' o.1 o.2 ζ p =
      ∑ t : SIx A, a o t p * discRep A t.1 t.2 η ((D o.1).ψ p))
    (hn : ∀ j k, neckConst A' j k ζ = neckConst A (πn j) k η ∧
      neckRep A' j k ζ = neckRep A (πn j) k η) :
    IsRep (A := A') ζ (p1csTr A A' δ h0 hmono D a hc hs πn 0 v) := by
  rw [p1csTr_zero]
  refine ⟨fun i k => ?_, fun j k => ⟨?_, ?_⟩⟩
  · have hv' : ∀ t : SIx A, (fun x => a (i, k) t x * H.val (v.1 t) ((D i).ψ x)) =ᵐ[cyl]
        fun x => a (i, k) t x * discRep A t.1 t.2 η ((D i).ψ x) := fun t =>
      ChartChange.comp_congr (hs (i, k) t) (hv.1 t.1 t.2)
    have hsum : ∀ᵐ x ∂cyl, ∀ t : SIx A,
        (D i).compMul (a (i, k) t) (H.val (v.1 t)) x =
          a (i, k) t x * discRep A t.1 t.2 η ((D i).ψ x) := by
      rw [ae_all_iff]
      intro t
      filter_upwards [ChartChange.coeFn_compMul (hc (i, k) t).continuous (hs (i, k) t)
        (H.val (v.1 t)), hv' t] with x h1 h2
      rw [h1, h2]
    change (H.val (p1csTrBlock A A' δ h0 hmono D a hc hs 0 (i, k) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [val_p1csTrBlock]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun t => (D i).compMul (a (i, k) t) (H.val (v.1 t)), hsum] with x h1 h2
    rw [h1, hd (i, k) x]
    exact Finset.sum_congr rfl fun t _ => h2 t
  · have hnb : neckBlock (p1csTrLvl A A' δ h0 hmono D a hc hs πn 0 v) j k =
        neckBlock v (πn j) k := rfl
    rw [hnb]
    exact (hv.2 (πn j) k).1.trans (hn j k).1.symm
  · have hnb : neckBlock (p1csTrLvl A A' δ h0 hmono D a hc hs πn 0 v) j k =
        neckBlock v (πn j) k := rfl
    rw [hnb, (hn j k).2]
    exact (hv.2 (πn j) k).2

end Tr

end GWMemoir

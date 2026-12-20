import GWMemoir.P1CSmInv2

/-!
# The inverse of the corner chart map into the smooth chart: block transfers with vanishing necks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (p. 66: the norms of
`H^{3,δ₀}_c(S, u*TQ)` as finite sums of semi-norms) and Lemma 3.17 (p. 72), for the inverse of
the chart map `τ_C : C → Ψ_sm` of `GWMemoir.P1CSmTo1`.

The block operator `p1csTr` of `GWMemoir.P1CSmTo6` reads every neck of the target atlas at a neck
of the source atlas.  For the inverse the sections of `twoSpheres` at the two nodes of the chain
are moved back to the chain, where each of them vanishes near the two nodal points of the other
node.  This file allows target necks which read nothing:

* `p1csTrOLvl`, **`p1csTrO`**: the block operator `v ↦ (∑_t a_{o,t} · (v_t ∘ ψ_o))_o` on the
  discs and `v ↦ (v_{π j})_j` on the necks, with `π j : Option` and the block `0` where
  `π j = none`, as an sc-operator;
* **`p1csTrO_isRep`**: it maps the representatives of `η` to those of `ζ` under the disc
  identities, the neck identities at the necks with `π j = some j'`, and the vanishing of the
  neck data of `ζ` at the necks with `π j = none`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

/-! ## 1. The block operator with vanishing necks -/

section Tr

variable {Q Q' : Type} [TopologicalSpace Q] [ChartedSpace E2 Q] [IsManifold 𝓘(ℝ, E2) ∞ Q]
  [TopologicalSpace Q'] [ChartedSpace E2 Q'] [IsManifold 𝓘(ℝ, E2) ∞ Q']
  {m m' : ℕ} {X : NodalSurface m} {X' : NodalSurface m'} {u : X.S → Q} {u' : X'.S → Q'}
  (A : SectionAtlas (E := E2) X u) (A' : SectionAtlas (E := E2) X' u')
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (D : Fin A'.nd → ChartChange) (a : SIx A' → SIx A → ℝ × ℝ → ℝ)
  (hc : ∀ o t, ContDiff ℝ ∞ (a o t)) (hs : ∀ o t, tsupport (a o t) ⊆ (D o.1).K)
  (πn : Fin A'.nn → Option (Fin A.nn))

/-- The disc block `o` of the transfer: `v ↦ ∑_t a_{o,t} · (v_t ∘ ψ_o)`. -/
def p1csTrOBlock (n : ℕ) (o : SIx A') :
    (blocks A δ h0 hmono) n →L[ℝ] H (3 + n) (Neck.δ_nonneg δ h0 hmono n) :=
  ∑ t, ((D o.1).op (3 + n) (Neck.δ_nonneg δ h0 hmono n) (hc o t) (hs o t)
      (Neck.δ_nonneg δ h0 hmono n)).comp
        ((ContinuousLinearMap.proj t).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The neck block `o` of the transfer: the block `π o.1` of the source, or `0`. -/
def p1csTrONk (n : ℕ) (o : Fin A'.nn × Fin (Module.finrank ℝ E2)) :
    (blocks A δ h0 hmono) n →L[ℝ] (Neck.scCylC δ h0 hmono) n :=
  (πn o.1).elim 0 fun j => (ContinuousLinearMap.proj (j, o.2)).comp
    (ContinuousLinearMap.snd ℝ _ _)

/-- **The transfer on level `n`**: the disc blocks `p1csTrOBlock`, the neck blocks reindexed
by `π`. -/
def p1csTrOLvl (n : ℕ) : (blocks A δ h0 hmono) n →L[ℝ] (blocks A' δ h0 hmono) n :=
  (ContinuousLinearMap.pi fun o => p1csTrOBlock A A' δ h0 hmono D a hc hs n o).prod
    (ContinuousLinearMap.pi fun o : Fin A'.nn × Fin (Module.finrank ℝ E2) =>
      p1csTrONk A A' δ h0 hmono πn n o)

variable {A A' δ h0 hmono D a hc hs πn}

lemma val_p1csTrOBlock (n : ℕ) (o : SIx A') (v : (blocks A δ h0 hmono) n) :
    H.val (p1csTrOBlock A A' δ h0 hmono D a hc hs n o v) =
      ∑ t, (D o.1).compMul (a o t) (H.val (v.1 t)) := by
  rw [p1csTrOBlock, _root_.sum_apply]
  refine (map_sum (valCLM (3 + n) (Neck.δ_nonneg δ h0 hmono n)) _ _).trans
    (Finset.sum_congr rfl fun t _ => ?_)
  exact ChartChange.val_op (hc o t) (hs o t) (Neck.δ_nonneg δ h0 hmono n) _

variable (A A' δ h0 hmono D a hc hs πn)

lemma p1cs_toBase_trOLvl (n : ℕ) (w : (blocks A δ h0 hmono) n) :
    (blocks A' δ h0 hmono).toBase n (p1csTrOLvl A A' δ h0 hmono D a hc hs πn n w) =
      p1csTrOLvl A A' δ h0 hmono D a hc hs πn 0 ((blocks A δ h0 hmono).toBase n w) := by
  refine Prod.ext (funext fun o => ?_) (funext fun o => ?_)
  · apply valCLM_injective (m := 3) (hδ := Neck.δ_nonneg δ h0 hmono 0)
    refine (val_blocks_toBase n _ o).trans ?_
    change H.val (p1csTrOBlock A A' δ h0 hmono D a hc hs n o w) =
      H.val (p1csTrOBlock A A' δ h0 hmono D a hc hs 0 o ((blocks A δ h0 hmono).toBase n w))
    rw [val_p1csTrOBlock, val_p1csTrOBlock]
    exact Finset.sum_congr rfl fun t _ => by rw [val_blocks_toBase]
  · change ((blocks A' δ h0 hmono).toBase n (p1csTrOLvl A A' δ h0 hmono D a hc hs πn n w)).2 o =
      p1csTrONk A A' δ h0 hmono πn 0 o ((blocks A δ h0 hmono).toBase n w)
    rw [p1cs_neck_toBase]
    change (Neck.scCylC δ h0 hmono).toBase n (p1csTrONk A A' δ h0 hmono πn n o w) = _
    unfold p1csTrONk
    rcases πn o.1 with _ | j
    · exact map_zero _
    · exact (p1cs_neck_toBase n w _).symm

/-- **The transfer as an sc-operator** from the blocks of `A` to those of `A'`. -/
def p1csTrO : ScOperator (blocks A δ h0 hmono) (blocks A' δ h0 hmono) :=
  IsScOperator.toScOperator (T₀ := p1csTrOLvl A A' δ h0 hmono D a hc hs πn 0)
    fun n => ⟨p1csTrOLvl A A' δ h0 hmono D a hc hs πn n,
      p1cs_toBase_trOLvl A A' δ h0 hmono D a hc hs πn n⟩

lemma p1csTrO_zero :
    p1csTrO A A' δ h0 hmono D a hc hs πn 0 = p1csTrOLvl A A' δ h0 hmono D a hc hs πn 0 :=
  IsScOperator.toScOperator_zero _

variable {A A' δ h0 hmono D a hc hs πn}

/-- **The transfer maps the representatives of `η` to those of `ζ`** when, disc by disc, the
representative of `ζ` is `∑_t a_{o,t} · (rep_t(η) ∘ ψ_o)`, at the necks `j` with `π j = j'` the
constant and the representative of `ζ` are those of `η` at `j'`, and at the necks with
`π j = none` they vanish. -/
theorem p1csTrO_isRep {η : Section E2 X} {ζ : Section E2 X'} {v : (blocks A δ h0 hmono) 0}
    (hv : IsRep (A := A) η v)
    (hd : ∀ o : SIx A', ∀ p, discRep A' o.1 o.2 ζ p =
      ∑ t : SIx A, a o t p * discRep A t.1 t.2 η ((D o.1).ψ p))
    (hn : ∀ j j', πn j = some j' → ∀ k, neckConst A' j k ζ = neckConst A j' k η ∧
      neckRep A' j k ζ = neckRep A j' k η)
    (hz : ∀ j, πn j = none → ∀ k, neckConst A' j k ζ = 0 ∧ neckRep A' j k ζ = 0) :
    IsRep (A := A') ζ (p1csTrO A A' δ h0 hmono D a hc hs πn 0 v) := by
  rw [p1csTrO_zero]
  refine ⟨fun i k => ?_, fun j k => ?_⟩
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
    change (H.val (p1csTrOBlock A A' δ h0 hmono D a hc hs 0 (i, k) v) : ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [val_p1csTrOBlock]
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
      fun t => (D i).compMul (a (i, k) t) (H.val (v.1 t)), hsum] with x h1 h2
    rw [h1, hd (i, k) x]
    exact Finset.sum_congr rfl fun t _ => h2 t
  · have hnb : neckBlock (p1csTrOLvl A A' δ h0 hmono D a hc hs πn 0 v) j k =
        p1csTrONk A A' δ h0 hmono πn 0 (j, k) v := rfl
    unfold p1csTrONk at hnb
    rcases hπ : πn j with _ | j'
    · rw [hπ] at hnb
      rw [hnb]
      obtain ⟨h1, h2⟩ := hz j hπ k
      refine ⟨h1.symm, ?_⟩
      rw [h2]
      exact val_zero_ae
    · rw [hπ] at hnb
      rw [hnb]
      obtain ⟨h1, h2⟩ := hn j j' hπ k
      exact ⟨(hv.2 j' k).1.trans h1.symm, h2 ▸ (hv.2 j' k).2⟩

end Tr

end GWMemoir

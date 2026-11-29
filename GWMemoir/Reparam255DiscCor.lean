import GWMemoir.Reparam255Disc

/-!
# The corollary after Theorem 2.55, when the pieces are discs

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6, p. 57.

**Statement in the memoir.**  `S`, `S'` are pieces of Riemann surfaces with points `z`, `z'`,
open neighbourhoods `O(z)`, `O(z')`, and `(v, s) ↦ φ_v(s)`, `V × O(z') → S`, is a smooth map with
`φ_v(O(z')) ⊂ O(z)`, each `φ_v` a smooth embedding.  `E` is the space of `H³` maps `O(z) → ℝⁿ`
with the sc-structure `H^{3+m}`, and `F` the space of the same type on a compact subdomain
`K ⊂ O(z')` with smooth boundary.  Then `Ψ : V ⊕ E → F`, `Ψ(v, u) = (u ∘ φ_v)|K`, is sc-smooth.

**The case formalized here.**  All pieces are the closed unit disc: `S = S' = D`,
`O(z) = O(z') = D` (the boundary circle is a null set, so `H^{3+m}` of `D` and of `int D` are the
same space of restrictions), and `φ` a family as in Theorem 2.55 (`rpD_DiscFamily`: diffeomorphisms
of `D` with compact support in `int D`, uniform in `v`).  `K ⊆ D` is any measurable subset, for
instance a closed disc `rpD_discR r`, `0 < r ≤ 1`, which has smooth boundary; `F_m = H^{ℓ+m}(K, ℝⁿ)`
is the restriction space `rpD_Hon ℓ δ K` of `GWMemoir.Reparam255DiscSpace`.  Then
`Ψ = res_K ∘ Φ`, with `res_K : H^{ℓ+m}(D) → H^{ℓ+m}(K)` the restriction sc-operator.

General embeddings `φ_v : O(z') → S` without compact support, and pieces other than discs, are not
treated here.

## Main results

* `rpD_res`: the restriction sc-operator `H^{ℓ+m}(D) → H^{ℓ+m}(K)`.
* **`memoir_corollary_2_55_disc`**: `Ψ` is sc-smooth on `V ⊕ H^{ℓ+m}(D, ℝⁿ)`, and
  `Ψ(v, [u]) = [w]` with `wᵢ(ι x) = uᵢ(ι(φ_v x))` for a.e. `x ∈ K`.
* An `example` with the cut-off rotations and `K` the disc of radius `1/2`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (δ_nonneg Zs famMap famDom IsScFam)
open GWMemoir.Reparam255

noncomputable section

namespace GWMemoir.Reparam255Disc

/-! ## 1. Restriction to a subset -/

section Res

variable (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
variable {K : Set (ℝ × ℝ)} (hKD : K ⊆ rpD_D) (hK : MeasurableSet K)

include hKD in
lemma rpD_levelSub_mono (m : ℕ) (u : (Zs δ h0 hmono ℓ) m)
    (hu : u ∈ (Zs δ h0 hmono ℓ).levelSub (rpD_van ℓ δ h0 hmono rpD_D rpD_measurableSet_D) m) :
    u ∈ (Zs δ h0 hmono ℓ).levelSub (rpD_van ℓ δ h0 hmono K hK) m := by
  rw [rpD_mem_levelSub] at hu ⊢
  filter_upwards [hu] with y hy hyK
  exact hy (hKD hyK)

/-- **The restriction `H^{ℓ+m}(D) → H^{ℓ+m}(K)`**, `[u]_D ↦ [u]_K`. -/
def rpD_res : ScOperator (rpD_HD ℓ δ h0 hmono) (rpD_Hon ℓ δ h0 hmono K hK) where
  lvl m := ((Zs δ h0 hmono ℓ).levelSub (rpD_van ℓ δ h0 hmono rpD_D rpD_measurableSet_D) m).liftQL
    ((Zs δ h0 hmono ℓ).levelSub (rpD_van ℓ δ h0 hmono K hK) m).mkQL fun u hu =>
      (Submodule.Quotient.mk_eq_zero _).2 (rpD_levelSub_mono ℓ δ h0 hmono hKD hK m u hu)
  incl_comm m x := by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    rfl

lemma rpD_res_mk (m : ℕ) (u : (Zs δ h0 hmono ℓ) m) :
    rpD_res ℓ δ h0 hmono hKD hK m (rpD_mk ℓ δ h0 hmono rpD_D rpD_measurableSet_D m u) =
      rpD_mk ℓ δ h0 hmono K hK m u := rfl

end Res

/-! ## 2. The corollary -/

section Cor

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
variable {V : Set W} {φ : W × (ℝ × ℝ) → ℝ × ℝ}

/-- The family `v ↦ res_K ∘ Φ(v, ·)` on `H^{ℓ+m}(D, ℝⁿ) → H^{ℓ+m}(K, ℝⁿ)`. -/
def rpD_TK (hF : rpD_DiscFamily V φ) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
    {K : Set (ℝ × ℝ)} (hKD : K ⊆ rpD_D) (hK : MeasurableSet K) (n : ℕ) (v : W) :
    ScOperator (rpD_HDn ℓ δ h0 hmono n) (finPiSc fun _ : Fin n => rpD_Hon ℓ δ h0 hmono K hK) :=
  (rpD_diagOp (rpD_res ℓ δ h0 hmono hKD hK)).comp
    ((rpD_TDn hF ℓ δ h0 hmono n v).comp (ScOperator.id _))

open Classical in
/-- **The map `Ψ(v, u) = (u ∘ φ_v)|K`** on `V ⊕ H^{ℓ+m}(D, ℝⁿ)` (`0` if the hypotheses do not
hold). -/
def rpD_Ψ (φ : W × (ℝ × ℝ) → ℝ × ℝ) (V : Set W) {K : Set (ℝ × ℝ)} (hKD : K ⊆ rpD_D)
    (hK : MeasurableSet K) (n ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    ((ScBanach.const W).prod (rpD_HDn ℓ δ h0 hmono n)) 0 →
      (finPiSc fun _ : Fin n => rpD_Hon ℓ δ h0 hmono K hK) 0 :=
  if hF : rpD_DiscFamily V φ then famMap (rpD_TK hF ℓ δ h0 hmono hKD hK n) else fun _ => 0

/-- **The corollary after Theorem 2.55** (HWZ, *Applications of Polyfold Theory I*, p. 57), when
all pieces are the disc `D` and `φ` is a family as in Theorem 2.55: for a measurable `K ⊆ D`
(e.g. a closed disc, with smooth boundary), `Ψ : V ⊕ H^{ℓ+m}(D, ℝⁿ) → H^{ℓ+m}(K, ℝⁿ)`,
`Ψ(v, u) = (u ∘ φ_v)|K`, is sc-smooth (the memoir: `ℓ = 3`).  The second part: for
representatives `uᵢ`, `Ψ(v, [u]) = [w]` with `wᵢ(ι x) = uᵢ(ι(φ_v x))` for a.e. `x ∈ K`. -/
theorem memoir_corollary_2_55_disc (hF : rpD_DiscFamily V φ) {K : Set (ℝ × ℝ)} (hKD : K ⊆ rpD_D)
    (hK : MeasurableSet K) (n ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) :
    IsScSmooth (famDom (rpD_HDn ℓ δ h0 hmono n) V) (rpD_Ψ φ V hKD hK n ℓ δ h0 hmono) ∧
      ∀ v ∈ V, ∀ u : Fin n → (Zs δ h0 hmono ℓ) 0, ∃ w : Fin n → (Zs δ h0 hmono ℓ) 0,
        rpD_Ψ φ V hKD hK n ℓ δ h0 hmono
            (v, fun i => rpD_mk ℓ δ h0 hmono rpD_D rpD_measurableSet_D 0 (u i)) =
          (fun i => rpD_mk ℓ δ h0 hmono K hK 0 (w i)) ∧
        ∀ i, ∀ᵐ x ∂(volume.restrict K),
          valCLM _ _ (w i) (rpD_ι x) = valCLM _ _ (u i) (rpD_ι (φ (v, x))) := by
  have e : rpD_Ψ φ V hKD hK n ℓ δ h0 hmono = famMap (rpD_TK hF ℓ δ h0 hmono hKD hK n) := by
    rw [rpD_Ψ, dif_pos hF]
  rw [e]
  refine ⟨fun k => (((rpD_isScFam_TDn hF ℓ δ h0 hmono n k).sandwich
      (rpD_diagOp (rpD_res ℓ δ h0 hmono hKD hK)) (ScOperator.id _)).isSck hF.isOpen),
    fun v hv u => ?_⟩
  refine ⟨fun i => rpD_T hF ℓ δ h0 hmono v 0 (u i), funext fun i => ?_, fun i => ?_⟩
  · change rpD_res ℓ δ h0 hmono hKD hK 0
      (rpD_TD hF ℓ δ h0 hmono v 0 (rpD_mk ℓ δ h0 hmono rpD_D rpD_measurableSet_D 0 (u i))) = _
    rw [rpD_TD_mk hF ℓ δ h0 hmono hv 0 (u i)]
    rfl
  · rw [ae_restrict_iff' hK]
    filter_upwards [rpD_coeFn_T_disc (hF := hF) hv 0 (u i)] with x hx hxK
    exact hx (hKD hxK)

end Cor

/-- The corollary applies to the cut-off rotations, with `K` the closed disc of radius `1/2`,
maps into `ℝ²`, `ℓ = 3` and the weights `δ_m = m`. -/
example : IsScSmooth (famDom (rpD_HDn 3 (fun m : ℕ => (m : ℝ)) (Nat.cast_nonneg 0)
    Nat.strictMono_cast 2) (univ : Set ℝ))
    (rpD_Ψ rpD_rot univ (rpD_discR_sub (r := 1 / 2) (by norm_num [abs_of_pos]))
      (rpD_measurableSet_discR (1 / 2)) 2 3 (fun m : ℕ => (m : ℝ)) (Nat.cast_nonneg 0)
      Nat.strictMono_cast) :=
  (memoir_corollary_2_55_disc rpD_rotFamily _ _ 2 3 _ _ _).1

end GWMemoir.Reparam255Disc

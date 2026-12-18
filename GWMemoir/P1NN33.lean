import GWMemoir.P1NN32
import GWMemoir.P1GlobTrans

/-!
# Two ghost-bubble charts of one stratum: the local form off the smooth chart from two halves

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17 and Theorem 3.13
(the transitions between charts of the same type), for the ghost-bubble charts of
`Z̄_{0,3}(ℙ¹, [ℙ¹])` and the global model of `GWMemoir.P1GlobTrans`.

The local form `P1gScLocOff Ψ Ψ₀ V₁` of the transition at the points of the overlap outside `V₁`
(for two ghost-bubble charts `N_{s,j}`, `N_{s,j'}` of the global model this is the input `offNN`
of `P1GTransIn`, and `P1NNScLocNear` of `GWMemoir.P1NN3`) splits, as in
`GWMemoir.p1nst_scLoc_of_fwd_inv`, into

* `P1nnOpenOff`: the overlap is a neighbourhood of each of these points;
* `P1nnFwdOff`: near each of them, `τ` agrees on the overlap with a map sc-smooth on a
  neighbourhood (the forward half: for `N_s(c) → N_s(c')` over `a = 0` this is the construction
  of `GWMemoir.p1nn_sec_zero`, which must still be extended across `a = 0`);
* `P1nnInvOff`: near each `τ(q₀)`, a map sc-smooth on a neighbourhood with values in the overlap
  which `τ` inverts from the left (for the pair of two ghost-bubble charts: the forward half of
  the reversed pair).

## Main results

* **`p1g_scLocOff_of_fwd_inv`**: the three conditions give `P1gScLocOff Ψ Ψ₀ V₁`;
  `p1nn_offHalves_self`: they hold for a chart with itself;
* **`p1nn_near_of_fwd_inv`**: the same for `P1NNScLocNear` of two ghost-bubble charts;
* **`p1g_offNN_of_near`**: `P1NNScLocNear` for the charts `N_{s,j}`, `N_{s,j'}` of the global
  model with `V₁` their overlap with the smooth chart is the field `offNN` of `P1GTransIn`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The local form off `V₁` from two halves -/

section Gen

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}
  {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

variable (Φ Φ₀ : (t4gCat Ob haut).Uniformizer) (V₁ : Set Φ.O)

/-- **The overlap is a neighbourhood** of each of its points outside `V₁`. -/
def P1nnOpenOff : Prop :=
  ∀ q₀ ∈ p1nstV Φ Φ₀, q₀ ∉ V₁ → p1nstV Φ Φ₀ ∈ 𝓝 q₀

/-- **The forward half off `V₁`**: near every point of the overlap outside `V₁`, `τ` agrees on the
overlap with a map sc-smooth on a neighbourhood. -/
def P1nnFwdOff [Nonempty Φ₀.O] : Prop :=
  ∀ q₀ ∈ p1nstV Φ Φ₀, q₀ ∉ V₁ → ∃ U : Set Φ.O, IsOpen U ∧ q₀ ∈ U ∧ ∃ F : Φ.O → Φ₀.O,
    Φ.P.IsScSmoothOn Φ₀.P F U ∧ ∀ q ∈ U ∩ p1nstV Φ Φ₀, F q = p1nstTau Φ Φ₀ q

/-- **The inverse half off `V₁`**: near every `τ(q₀)`, `q₀` in the overlap outside `V₁`, a map
sc-smooth on a neighbourhood, with values in the overlap, which `τ` inverts from the left. -/
def P1nnInvOff [Nonempty Φ₀.O] : Prop :=
  ∀ q₀ ∈ p1nstV Φ Φ₀, q₀ ∉ V₁ → ∃ Z : Set Φ₀.O, IsOpen Z ∧ p1nstTau Φ Φ₀ q₀ ∈ Z ∧
    ∃ G : Φ₀.O → Φ.O, Φ₀.P.IsScSmoothOn Φ.P G Z ∧
      ∀ z ∈ Z, G z ∈ p1nstV Φ Φ₀ ∧ p1nstTau Φ Φ₀ (G z) = z

variable {Φ Φ₀ V₁}

/-- **`P1gScLocOff` from the two halves**, where the overlap is a neighbourhood of the points
outside `V₁`. -/
theorem p1g_scLocOff_of_fwd_inv [Nonempty Φ₀.O] [Subsingleton Φ.G]
    (hV : P1nnOpenOff Φ Φ₀ V₁) (hF : P1nnFwdOff Φ Φ₀ V₁) (hI : P1nnInvOff Φ Φ₀ V₁) :
    P1gScLocOff Φ Φ₀ V₁ := by
  intro q₀ hq₀ hq₁
  obtain ⟨U, hUo, hq₀U, F, hFs, hFτ⟩ := hF q₀ hq₀ hq₁
  obtain ⟨Z, hZo, hτZ, G, hGs, hGZ⟩ := hI q₀ hq₀ hq₁
  set V := p1nstV Φ Φ₀
  set τ := p1nstTau Φ Φ₀
  set W := (U ∩ interior V) ∩ F ⁻¹' Z with hW
  have hUV : IsOpen (U ∩ interior V) := hUo.inter isOpen_interior
  have hWo : IsOpen W :=
    (hFs.continuousOn.mono inter_subset_left).isOpen_inter_preimage hUV hZo
  have hWV : W ⊆ V := fun q hq => interior_subset hq.1.2
  have hFτ' : ∀ q ∈ W, F q = τ q := fun q hq => hFτ q ⟨hq.1.1, hWV hq⟩
  have hτW : ∀ q ∈ W, τ q ∈ Z := fun q hq => by
    rw [← hFτ' q hq]
    exact hq.2
  have hGτ : ∀ q ∈ W, G (τ q) = q := fun q hq =>
    p1nstTau_injOn (hGZ _ (hτW q hq)).1 (hWV hq) (hGZ _ (hτW q hq)).2
  have himg : τ '' W = Z ∩ G ⁻¹' W := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨hτW q hq, by change G (τ q) ∈ W; rw [hGτ q hq]; exact hq⟩
    · rintro ⟨hz, hGz⟩
      exact ⟨G z, hGz, (hGZ z hz).2⟩
  have himgo : IsOpen (τ '' W) := by
    rw [himg]
    exact hGs.continuousOn.isOpen_inter_preimage hZo hWo
  have hq₀W : q₀ ∈ W := by
    refine ⟨⟨hq₀U, mem_interior_iff_mem_nhds.2 (hV q₀ hq₀ hq₁)⟩, ?_⟩
    change F q₀ ∈ Z
    rw [hFτ q₀ ⟨hq₀U, hq₀⟩]
    exact hτZ
  refine ⟨W, G, hq₀W, hWV, ?_⟩
  refine ⟨(hFs.mono hWo fun q hq => hq.1.1).congr fun q hq => hFτ' q hq,
    hGs.mono himgo fun z hz => (himg ▸ hz).1, fun q hq => ⟨q, hq, rfl⟩, ?_, hGτ, ?_⟩
  · intro z hz
    exact (himg ▸ hz).2
  · intro z hz
    exact (hGZ z (himg ▸ hz).1).2

/-- **Witness**: for a chart with a trivial group and itself the three halves hold for every
`V₁`. -/
theorem p1nn_offHalves_self [Nonempty Φ.O] [Subsingleton Φ.G] (V₁ : Set Φ.O) :
    P1nnOpenOff Φ Φ V₁ ∧ P1nnFwdOff Φ Φ V₁ ∧ P1nnInvOff Φ Φ V₁ := by
  have e : p1nstV Φ Φ = univ := eq_univ_of_forall fun q => ⟨q, ⟨StableMap.Iso.refl _⟩⟩
  refine ⟨fun q₀ _ _ => by rw [e]; exact univ_mem, fun q₀ _ _ => ?_, fun q₀ _ _ => ?_⟩
  · exact ⟨univ, isOpen_univ, mem_univ _, id, MPolyfold.isScSmoothMap_id,
      fun q _ => (p1nstTau_self q).symm⟩
  · exact ⟨univ, isOpen_univ, mem_univ _, id, MPolyfold.isScSmoothMap_id,
      fun z _ => ⟨⟨z, ⟨StableMap.Iso.refl _⟩⟩, p1nstTau_self z⟩⟩

end Gen

/-! ## 2. Two ghost-bubble charts -/

section Pair

variable {c c' : p1Conf3} {r r' : ℝ}
  {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (s : Fin 3) (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
  (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
  (h1 : ∀ j, A.s0 j = 1)
  (hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i)
  (hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i)

local notation "Φ₁" => p1nstN s h hS h1 hN (haut := haut)
local notation "Φ₂" => p1nstN s h' hS' h1 hN' (haut := haut)

/-- **`P1NNScLocNear` from the two halves** off `V₁`. -/
theorem p1nn_near_of_fwd_inv {V₁ : Set (Φ₁).O} (hV : P1nnOpenOff Φ₁ Φ₂ V₁)
    (hF : P1nnFwdOff Φ₁ Φ₂ V₁) (hI : P1nnInvOff Φ₁ Φ₂ V₁) :
    P1NNScLocNear s h hS h' hS' h1 hN hN' (haut := haut) V₁ :=
  p1g_scLocOff_of_fwd_inv hV hF hI

end Pair

/-! ## 3. The input `offNN` of the global model -/

section Glob

variable {nN nT nC : ℕ} (D : P1GData nN nT nC)

/-- **`P1NNScLocNear` for two ghost-bubble charts of the global model is the input `offNN`**: for
the charts `N_{s,j}`, `N_{s,j'}` of `P1GData` (centres `c_{s,j}`, `c_{s,j'}`, radii `r_{s,j}`,
`r_{s,j'}`) and `V₁` the overlap of `N_{s,j}` with the smooth chart, `P1NNScLocNear` is
`P1gScLocOff (Ψ_{N s j}) (Ψ_{N s j'}) (p1gV D (.N s j))`. -/
theorem p1g_offNN_of_near (s : Fin 3) (j j' : Fin nN)
    (H : P1NNScLocNear (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := Neck.isCutoff_stdCutoff)
      (haut := p1g_haut D) s (D.hRN s j) (D.hSN s j) (D.hRN s j') (D.hSN s j') D.h1
      (p1gSub D (.N s j)) (p1gSub D (.N s j')) (p1gV D (.N s j))) :
    P1gScLocOff (p1gPsi D (.N s j)) (p1gPsi D (.N s j')) (p1gV D (.N s j)) :=
  H

/-- **The input `offNN` from `P1NNScLocNear` for every pair `j < j'`.** -/
theorem p1g_offNN_of_near_all
    (H : ∀ s j j', j < j' →
      P1NNScLocNear (hG := D.hG) (hσ := D.hσ) (hδ0 := D.CT.hδ0) (hβ := Neck.isCutoff_stdCutoff)
        (haut := p1g_haut D) s (D.hRN s j) (D.hSN s j) (D.hRN s j') (D.hSN s j') D.h1
        (p1gSub D (.N s j)) (p1gSub D (.N s j')) (p1gV D (.N s j))) :
    ∀ s j j', j < j' →
      P1gScLocOff (p1gPsi D (.N s j)) (p1gPsi D (.N s j')) (p1gV D (.N s j)) :=
  fun s j j' hjj => p1g_offNN_of_near D s j j' (H s j j' hjj)

end Glob

end GWMemoir

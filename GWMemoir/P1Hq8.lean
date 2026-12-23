import GWMemoir.P1Hq7

/-!
# A family of charts and a small family agree near the solutions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`, for the space `Z` given by a family of charts with bundle data.

* `P1hqSol`: the conditions on the family at the solutions of `∂̄_J u = 0`;
* `P1hqLoc`: the comparison of the family with a small family at the solutions;
* **`p1hq_fam_match`**: the model of `W → Z` and that of a small family agree near the solutions.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The conditions at the solutions -/

section Cond

variable {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 p1zfd)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The conditions on a family of charts at the solutions of `∂̄_J u = 0`**: the section of
a chart vanishes only at the maps with `∂̄_J u = 0`; these maps are of arithmetic genus zero and of
the class `[ℙ¹]`; and every solution of the class `[ℙ¹]` is isomorphic to an object of a chart. -/
structure P1hqSol (Φ : κ → (t4gCat Ob haut).Uniformizer) (A : ∀ i, P1hmBd (Φ i)) : Prop where
  zero : ∀ i x, (A i).g x = 0 → ((A i).toB.ob x).dbar jStd = 0
  cls : ∀ i x, ((A i).toB.ob x).dbar jStd = 0 → P1soSol ((A i).toB.ob x)
  cov : ∀ α : StableMap omS2 3 3 p1zfd, P1soSol α → ∃ i x, Nonempty (((A i).toB.ob x).Iso α)

/-- **The charts of a family are comparable to the charts of the small family `X`** at every pair of
isomorphic solutions. -/
def P1hqLoc {Φ : κ → (t4gCat Ob haut).Uniformizer} (A : ∀ i, P1hmBd (Φ i)) (X : P1zbFam)
    (HX : P1zbIn X) : Prop :=
  ∀ i z j w, ((A i).toB.ob z).dbar jStd = 0 →
    Nonempty (((A i).toB.ob z).Iso ((p1zbW X HX j).ob w)) →
      P1zbLocAt (A i).toB (p1zbW X HX j) z w

end Cond

/-- On a small family the section represents `∂̄_J`. -/
theorem p1hq_small_rep {X : P1zbFam} (HX : P1zbIn X) (i) (x : (p1zbW X HX i).O) :
    (p1zbW X HX i).Rep (p1zbChG X HX i x)
      (((p1zbW X HX i).ob ((p1zbW X HX i).p (p1zbChG X HX i x))).dbar jStd) :=
  (p1zb_ofSec (R := p1zbRl X HX) i x).2

/-! ## 2. The match -/

section Fam

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 p1zfd)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hfin : ∀ i, ∀ α ∈ Ob i, ∀ β ∈ Ob i, Finite (StableMap.Iso α β)}
  {Ψ : ∀ i, (gwSub (Ob i) (hfin i)).Uniformizer}
  (hcov : ∀ α : (t4gCat Ob haut).Obj, ∃ i x, (t4gPsi Ob haut hfin Ψ i).obj x = α)
  (hG : ∀ i, Subsingleton (Ψ i).G) (hne : ∀ i, Nonempty (Ψ i).O)
  (hB : (t4gUC Ob haut hfin Ψ).HasClassUniformizers)
  (H : Theorem_3_13 (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ))
  (hPF : PointFinite (t4gUC Ob haut hfin Ψ))
  (h322 : Theorem_3_22 (t4gUC Ob haut hfin Ψ) (gwTransitionData H t4g_csClosed hPF))
  (h16 : Theorem_1_6_sc (t4gUC Ob haut hfin Ψ) (gwTransitionData H t4g_csClosed hPF) hB)
  {A : ∀ i, P1hmBd (t4gPsi Ob haut hfin Ψ i)}
  (hA : ∀ i, (A i).Ok (6 : ℕ)) (hAL : ∀ i j, P1zbLoc (A i).toB (A j).toB) {k' : ℕ} {δ' : ℝ}
  {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X : P1zbFam} (hX : P1zbAdm σ X) {HX : P1zbIn X}
  (τ : P1zbTr X HX) {oX : τ.Or} (hoX : τ.Nat oX) {w : τ.dat.Wit oX} (gd : P1hqGood τ.dat oX w)
  (hall : P1zfAll X.F) (hs : P1hqSol _ A) (hl : P1hqLoc A X HX)
  (hO : ∀ i, P1hpOr (A i).toB) {o : P1hpFOr hcov hG hne hB H hPF h322 h16 hA hAL k' δ'}
  (ho : P1hpFNat hcov hG hne hB H hPF h322 h16 hA hAL k' δ' o)

local notation "FS" => p1hqFS hcov hG hne hB H hPF h322 h16 hA hAL
local notation "FE" => p1hqFE hcov hG hne hB H hPF h322 h16 hA hAL
local notation "FF" => p1hpFF hcov hG hne hB H hPF h322 h16 hA hAL k' δ'

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
include S hX hoX gd hall hs hl hO ho in
/-- **The model of `W → Z` and the model of a small family agree near the solutions.** -/
theorem p1hq_fam_match :
    P1hqMatchFor (FS) (p1hqStr τ.dat) (FE) (p1hqEvF τ.dat) (FF) o (τ.dat.rep oX w).hF.2
      (τ.dat.rep oX w).hsec (τ.dat.rep oX w).o
      (P1hqR (S := FS) (S' := p1hqStr τ.dat) (fun i => (A i).toB) (fun i z => ⟨ULift.up i, z⟩)
        (p1zbW X HX) (fun i z => ⟨ULift.up i, z⟩)) :=
  fun hfF hsec o₁ e => p1hq_match (p1hq_ch_fam hcov hG hne hB H hPF h322 h16 hA hAL k' δ' hs.zero o hfF hsec o₁ e)
    (p1hq_ch_small τ w (fun i x h => funext (p1hq_small_sol τ gd i x h).holo) _ _ _ HEq.rfl)
    (fun i => (hA i).good) (p1zbW_good HX) (fun i => (hA i).tame)
    (fun j => MPolyfold.isTame_of_degIndex_eq_zero _ fun x => (p1g2_chartGood X.F j x).1)
    (fun i => (hO i).thin) (fun i => (hA i).rep) (p1hq_small_rep HX)
    (fun i => p1hpF_rd_nat hcov hG hne hB H hPF h322 h16 hA hAL i ho)
    (fun j => p1hqT_rd_nat τ S hX j hoX)
    (fun i z hz => by
      obtain ⟨⟨β, hβ⟩, hg⟩ := hall _ (hs.cls i z hz)
      obtain ⟨j, w, hw⟩ := p1gb_hcov X.F HX.choose HX.choose_spec ⟨β, hβ⟩
      refine ⟨j, w, ?_⟩
      have e : (p1zbW X HX j).ob w = β := congrArg Subtype.val hw
      rw [e]; exact hg)
    (fun j w hw => by
      have h0 := (p1gbAll_chartCR (p1zbNd X HX)).hz0 j w hw
      obtain ⟨i, z, g⟩ := hs.cov _ (p1hq_small_sol τ gd j w h0)
      exact ⟨i, z, g⟩)
    hl

end Fam

end GWMemoir

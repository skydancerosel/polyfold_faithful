import GWMemoir.P1Hq8
import GWMemoir.P1Hq1

/-!
# Theorem 1.12 over a family of charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`, for the space `Z` given by a point-finite family of charts with bundle data.

* **`p1hq_fam_inv`**: the solution set of `∂̄_J` is compact, the index is `6`, control pairs and
  admissible perturbations exist, and the invariant is `∫α₁ · ∫α₂ · ∫α₃`.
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

set_option maxHeartbeats 2000000 in -- the model bundle over all charts is large
include S hX hoX gd hall hs hl in
/-- **Theorem 1.12 over a family of charts**, for the natural orientation of `∂̄_J`: compact
solution set, index `6`, control pairs, admissible perturbations, and the value
`∫α₁ · ∫α₂ · ∫α₃` for all smooth `2`-forms on `S²`. -/
theorem p1hq_fam_inv
    (hev : Evaluation_ScSmooth E2 S2 hB H t4g_csClosed hPF h322 h16
      (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)))
    (hor : P1hmIndex hcov hG hne hB H hPF h322 h16 hA hAL k' δ') :
    P1jcInv (p1hmDbar hcov hG hne hB H hPF h322 h16 hA hAL k' δ')
      (p1hpF_rep hcov hG hne hB H hPF h322 h16 hA hAL hO o ho)
      (gwEv hev (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL)) := by
  have hCR := p1hm_crProps hcov hG hne hB H hPF h322 h16 hA hAL k' δ'
  have hbu := p1hm_bundle hcov hG hne hB H hPF h322 h16 hA hAL k' δ'
  have hF := dbarFunctor_mem_fredholm hCR
  have m0 := p1hq_fam_match hcov hG hne hB H hPF h322 h16 hA hAL S hX τ hoX gd hall hs hl hO ho
  have m := m0 (p1hpF_rep hcov hG hne hB H hPF h322 h16 hA hAL hO o ho).hF.2
    (p1hpF_rep hcov hG hne hB H hPF h322 h16 hA hAL hO o ho).hsec
    (p1hpF_rep hcov hG hne hB H hPF h322 h16 hA hAL hO o ho).o HEq.rfl
  have hgp := m.generalPosition hF (τ.dat.rep oX w).hF gd.gp
  have htr := P1hqMatch.transversal_of_gp (S := FS) (fS := FF) hF hgp
  have hc' := (SectionRep.hasCompactSolutionSet_iff (τ.dat.rep oX w).a).1 gd.compact
  have hcs := (SectionRep.hasCompactSolutionSet_iff
    (p1hpF_rep hcov hG hne hB H hPF h322 h16 hA hAL hO o ho).a).2 (m.compact hc')
  obtain ⟨obj, hobj⟩ := gd.small
  exact p1hq_inv_of_lifts τ.dat.D.hAs τ.dat.D.GS τ.dat.D.δs τ.dat.D.h0s τ.dat.D.hmonos
    τ.dat.D.rSm_pos τ.dat.D.rSm_le τ.dat.D.d τ.dat.D.hδs τ.dat.D.rSm_le_reg hCR hbu.2.1 hbu.1 hcs _
    rfl (hor _ rfl) hev htr hgp fun hfF hsec oo hoo =>
      (m0 hfF hsec oo hoo).lifts _ _ _ _ _ _ _ _ _ _ _ (p1hqEvF_smooth τ.dat)
        (p1hq_iso_fam hcov hG hne hB H hPF h322 h16 hA hAL) (hobj _ _ _ HEq.rfl)

end Fam

end GWMemoir

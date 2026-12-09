import GWMemoir.Torus4ZI4

/-!
# Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` from the local sheet formula at the constant maps, II

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b`; read through the 2021 book,
(9.21) (p. 441) and Theorem 9.5.4 (p. 438).

* `t4zi_kexact`, `t4zi_krfl`: `exact` and `rfl` with the definitional check left to the kernel.
* `t4zi_integral_ev`: `t4zi_integral_rep` for an sc-smooth map `ev` equal to `[(F, [Φ])]`.
* **`t4zi_integral`**: `∫_{S(∂̄_J, Λ₀)} ev^*τ = ε · covol(Λ) · 1`, the hypothesis `hint` of
  `memoir_theorem_1_12_torus4_zm`, from `T4ziSmLocal ε` (`t4zi_integral_ev`).
* **`memoir_theorem_1_12_torus4_zi`**: Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` with `hint`
  replaced by `T4ziSmLocal ε`, `ε = ±1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

universe u

/-! ### Two tactics leaving a definitional check to the kernel

The model terms of `Z_{0,4}(T^{2n})` reach the elaborator in two spellings, one with the nested
proofs of a definition abstracted into auxiliary lemmas; the elaborator's check that the two are
definitionally equal unfolds them, while the kernel's check (by proof irrelevance) is immediate.
The two tactics below assign the goal without the elaborator's check; the kernel checks the whole
term when the declaration is added. -/

open Lean Elab Tactic Meta in
/-- **`t4zi_kexact e`**: `exact e`, with the check that the type of `e` is the goal left to the
kernel; the holes `?_` of `e` become new goals. -/
elab "t4zi_kexact " e:term : tactic => withMainContext do
  let g ← getMainGoal
  let (v, gs) ← elabTermWithHoles e none `t4zi_kexact
  g.assign v
  replaceMainGoal gs

open Lean Elab Tactic Meta in
/-- **`t4zi_krfl`**: closes `a = b` by `Eq.refl a`, with the check `a ≡ b` left to the kernel. -/
elab "t4zi_krfl" : tactic => withMainContext do
  let g ← getMainGoal
  let some (_, a, _) := (← instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "t4zi_krfl: the goal is not an equality"
  g.assign (← mkEqRefl a)
  replaceMainGoal []

/-! ### `f̂^*τ` given as a pullback of an sc-smooth map equal to `[(F, [Φ])]` -/

section Pullback

open Polyfold.PolyfoldClass

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M)
  {Z : Type u} [TopologicalSpace Z] {p : PolyfoldStructure Z}

/-- **`∫_{(Θ, T̂)} ev^*τ = ε · covol(Λ) · 1` from the local values** (`t4zi_integral_rep`), for
an sc-smooth map `ev` equal to `[(F, [Φ])]` and a form `τ'` of degree `j + 2` equal to the class
of `τ`. -/
theorem t4zi_integral_ev {Y : Type u} [TopologicalSpace Y] {pr : Y → Z}
    (S : StrongPolyfoldBundleStructure pr) {fS : S.A.Obj → S.A.W} {j : ℕ}
    (P : OrientedRegularPerturbation S.A fS (j + 1)) {c : PolyfoldClass Z}
    (hS : (⟦S.toPolyfoldStructure⟧ : PolyfoldClass Z) = c) {d : PolyfoldClass X}
    (ev : ScMap c d) (τ' : ScForm d (j + 2))
    (hd : d = ⟦trivialStructure (manifoldMPolyfold I M h)⟧)
    {f : p.X.Obj → X} {hf : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) f}
    {hinv : ∀ φ : p.X.Mor, f (p.X.X.src φ) = f (p.X.X.tgt φ)} (Gm : Z → X)
    {hGm : ∀ x, Gm (p.β (p.X.X.π x)) = f x} {hp : (⟦p⟧ : PolyfoldClass Z) = c}
    (hev : HEq ev (toTrivialScMap p (manifoldMPolyfold I M h) hf hinv hGm hp))
    {τ : ManifoldForm I M (j + 1 + 1)} {hτ : ManifoldForm.ContMDiffForm I ∞ τ}
    (hτ' : HEq τ' (toScForm I M h τ hτ)) (hpS : p = S.toPolyfoldStructure)
    (L : TorusLattice E) [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (ε : ℝ) (G : S.A.X.OrbitSpace → M) (hGG : ∀ s, G s = h (Gm (S.γ s)))
    {K₀ : Set M} (hK₀ : IsClosed K₀) (hτ0 : ∀ q ∉ K₀, τ q = 0)
    (Φ : E × ℂ → S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)))
    (hΦm : ∀ K, MeasurableSet[borel (S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦeq : ∀ p q, Φ p = Φ q ↔ t4ziR p.2 = t4ziR q.2 ∧ -p.1 + q.1 ∈ L.Λ)
    (hsm : T4ziSmLoc P (t4ziForm S hS ev j τ') hm₀ ε Φ)
    (hphi : ∀ s : S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)), G s.1 ∈ K₀ →
      ∃ e : E, ∃ κ ∈ Metric.closedBall (-1 : ℂ) (1 / 2), Φ (e, κ) = s)
    (hg : ∀ p, t4ziν L ε p ≠ 0 → G (Φ p).1 ∈ K₀) :
    P.integral (t4ziForm S hS ev j τ') =
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) := by
  subst hd
  obtain rfl := eq_of_heq hev
  obtain rfl := eq_of_heq hτ'
  exact t4zi_integral_rep h P hS hf hinv hGm hp hpS τ hτ L hm₀ ε G hGG hK₀ hτ0 Φ hΦm hΦeq hsm
    hphi hg

end Pullback

/-! ### The model -/


variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j)
  (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0))
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) hT
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs
local notation "OZ" => zsOr L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "EvZ" => zsEvZ L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT
local notation "GZ" => t4ziG L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT

variable (hor : T4zcModelOrientable L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (t4fHL hskew H0) (t4fH322s hskew H0) hT k' δ' hδs)


local notation "bumpZ" => t4f_admitsBumpFunctions (hL := t4fHL hskew H0)
  (h322 := t4fH322s hskew H0) (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "bdZ" => t4f_boundary (hL := t4fHL hskew H0) (h322 := t4fH322s hskew H0)
  (hTF := TF) (hLF := LF) (h339 := PZ) (cZ)
local notation "CIZ" => zs_canonicalInput L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "TRZ" => t4zm_isTransversal_zs L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
local notation "ΦZ" => t4ziPhi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor

local notation "ωZ" => t4ziω L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- `G = h ∘ F ∘ γ` for the map `F` of `ev = [(F, [Φ])]` (`zsEv`). -/
theorem t4zi_G_eq [Fact L.Cocompact] (s : (OZ hor).a.S.A.X.OrbitSpace) :
    GZ s = Homeomorph.ulift
      ((fun z => (ULift.up (t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z) :
        ULift.{1} (TorusQ L × S2))) ((OZ hor).a.S.γ s)) :=
  rfl

set_option maxHeartbeats 4000000 in -- the model bundle over all charts is large
/-- **`∫_{S(∂̄_J, Λ₀)} ev^*τ = ε · covol(Λ) · 1`** (Theorem 9.5.4, `t4zi_integral_gen`), for one
control pair, from the local sheet formula `T4ziSmLoc` with sign `ε`; away from `χ⁻¹(B̄(−1, ½))`
the form `ev^*τ` vanishes on the sheets (`t4zi_ev_eq_zero_of`, `τ_{(x, w)} = b(χ w) · … = 0`),
and `ε 1_D b ≠ 0` only over `χ⁻¹(B̄(−1, ½))` (`t4zi_bump_mem`). -/
theorem t4zi_integral [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (ε : ℝ) {n U'}
    (hcc : (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n U')
    (hsm : T4ziSmLoc (t4ziP L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hcc) (ωZ)
      hm₀ ε (ΦZ)) :
    (trivialPerturbation (bumpZ) (bdZ) hcc.1 hcc.2.1 hcc (OZ hor) (CIZ hor) (TRZ hor)).integral
        (ωZ) = ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) := by
  t4zi_kexact t4zi_integral_ev Homeomorph.ulift (OZ hor).a.S
    (t4ziP L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hcc)
    (toPolyfoldStructure_mem (OZ hor).a.hS) (EvZ) (t4fTau L) rfl (p := gwRep (TF) (cZ))
    (fun z => (ULift.up (t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z) :
      ULift.{1} (TorusQ L × S2))) HEq.rfl
    HEq.rfl
    (t4zi_rep_eq L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor).symm L hm₀ ε (GZ)
    (t4zi_G_eq L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor)
    (K₀ := {q : TorusQ L × S2 | q.2 ∈ t4fK}) (isCompact_t4fK.isClosed.preimage continuous_snd)
    ?_ (ΦZ) (t4ziPhi_measurable L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor)
    (t4ziPhi_eq_iff L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor) ?_
    (fun s hs => t4zi_eq_phi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor s hs)
    (t4zi_bump_mem L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor ε)
  · intro q hq
    rw [t4fForm_apply]
    refine (congrArg (fun b : ℝ => b • _) ?_).trans (zero_smul ℝ _)
    exact notMem_support.1 fun h' => hq (t4fBump_support h')
  · t4zi_kexact hsm

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), with
the value of `∫_{S(∂̄_J, Λ₀)} ev^*τ` proved from the local sheet formula at the smooth constant
maps (`T4ziSmLocal ε`, `t4zi_integral`).  Then bump functions and `∂Z = ∅` hold, and every
admissible perturbation inherited from the orientation gives `∫_{S(∂̄_{J₀}, P)} ev^*τ =
ε · covol(Λ)`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zi [Fact L.Cocompact]
    (hcov : T4zcCover L J₀ hsq (t4zFam L c₀ qs))
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsm : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4ziSmLocal L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀ ε) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
        (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ) (OZ hor) (EvZ)
        (ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) ∧
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ≠ 0 := by
  obtain ⟨ε, hε, hsm⟩ := hsm
  t4zi_kexact memoir_theorem_1_12_torus4_zm L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs
    hcov hor hm₀ ?_
  refine ⟨ε, hε, fun _ _ hcc => ?_⟩
  t4zi_kexact t4zi_integral L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hm₀ ε hcc ?_
  t4zi_kexact hsm hcc

end GWMemoir

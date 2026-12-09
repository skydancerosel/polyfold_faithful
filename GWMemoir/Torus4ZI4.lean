import GWMemoir.Torus4ZI3

/-!
# Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})` from the local sheet formula at the constant maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z = Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)` and `τ = vol_Λ ⊗ b`; read through the 2021 book,
Definition 9.3.5 (p. 426), (9.21) (p. 441), Theorem 9.5.4 (p. 438) and Theorem 16.2.6 (p. 721).

* `t4ziPhi_eq_iff`: `Φ(p) = Φ(q)` exactly when `t4ziR p₂ = t4ziR q₂` and `q₁ − p₁ ∈ Λ`.
* `t4zi_bump_mem`: `ε 1_D(e) b(κ) ≠ 0` puts `γ(Φ(e, κ))` in `χ⁻¹(B̄(−1, ½))`.
* **`T4ziSmLocal ε`**: the local sheet formula at the smooth constant maps over `B̄(−1, ½)` with
  sign `ε` (`T4ziSmLoc` for `Λ₀ ∘ ∂̄_J`, `ev^*τ` and `Φ(e, κ) = |(t4ziR κ, [ξ_e])|`).
* `t4zi_integral_rep`: `t4zi_integral_gen` for `ω = f̂^*τ` read on a second copy of the
  structure; `f̂^*τ` vanishes on the sheets over `τ = 0` (`t4zi_ev_eq_zero_of_rep`).
* The integral and the theorem itself are in `GWMemoir.Torus4ZI5`.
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

/-! ### `f̂^*τ` read on a second copy of the structure -/

section Pullback

open Polyfold.PolyfoldClass

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] (h : X ≃ₜ M) {k : ℕ}
  {Z : Type u} [TopologicalSpace Z] {p : PolyfoldStructure Z}

/-- **`ev^*τ'` read on a strong polyfold bundle structure `S`**, as a form on `S.A` of degree
`j + 2` (the form `ω` of `T4ziSmLoc` and of the integral). -/
abbrev t4ziForm {Y : Type u} [TopologicalSpace Y] {pr : Y → Z}
    (S : StrongPolyfoldBundleStructure pr) {c : PolyfoldClass Z}
    (hS : (⟦S.toPolyfoldStructure⟧ : PolyfoldClass Z) = c) {W : Type u} [TopologicalSpace W]
    {d : PolyfoldClass W} (ev : ScMap c d) (j : ℕ) (τ' : ScForm d (j + 2)) :
    S.A.baseEP.epFormsInfty (j + 1 + 1) :=
  ScForm.toStructure S.toPolyfoldStructure hS (ScMap.pullback ev (j + 2) τ')

/-- **`f̂^*τ` vanishes on tuples tangent to a submanifold at `y` when `τ` vanishes at `G(y)`**
(2021 Theorem 16.2.6), read on a structure `q` equal to the structure `p` of `f̂`
(`t4zi_ev_eq_zero_of`). -/
theorem t4zi_ev_eq_zero_of_rep {f : p.X.Obj → X}
    (hf : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) f)
    (hinv : ∀ φ : p.X.Mor, f (p.X.X.src φ) = f (p.X.X.tgt φ)) {G : Z → X}
    (hG : ∀ x, G (p.β (p.X.X.π x)) = f x) {c : PolyfoldClass Z}
    (hp : (⟦p⟧ : PolyfoldClass Z) = c) {q : PolyfoldStructure Z}
    (hq : (⟦q⟧ : PolyfoldClass Z) = c) (hpq : p = q) (τ : ManifoldForm I M k)
    (hτ : ManifoldForm.ContMDiffForm I ∞ τ) {N : Set q.X.Obj}
    (hN : q.X.X.PObj.IsSmoothSubmanifold N) {y : q.X.Obj} (hy : y ∈ N)
    (hy0 : τ (h (G (q.β (q.X.X.π y)))) = 0)
    {α : Fin k → q.X.X.PObj.TangentSpace} (hα : ∀ i, α i ∈ q.X.X.PObj.submanifoldTangent N y) :
    (q.X.epFormsInftyEval k).ev (ScForm.toStructure q hq
      (ScMap.pullback (toTrivialScMap p (manifoldMPolyfold I M h) hf hinv hG hp) k
        (toScForm I M h τ hτ))) α = 0 := by
  subst hpq
  exact t4zi_ev_eq_zero_of h hf hinv hG hp τ hτ hN hy (by rw [← hG]; exact hy0) hα

/-- **`∫_{(Θ, T̂)} f̂^*τ = ε · covol(Λ) · 1` from the local values** (`t4zi_integral_gen`), for
`ω = f̂^*τ` read on a strong polyfold bundle structure `S` equal to the structure `p` of
`f̂ = [(F, [Φ])]`, and `G = h ∘ F ∘ γ`: the hypothesis on the vanishing of `ω` is reduced to
`τ = 0` off `K₀` (`t4zi_ev_eq_zero_of_rep`), and `G` is continuous (Remark 16.1.9). -/
theorem t4zi_integral_rep {Y : Type u} [TopologicalSpace Y] {pr : Y → Z}
    {S : StrongPolyfoldBundleStructure pr} {fS : S.A.Obj → S.A.W} {m : ℕ}
    (P : OrientedRegularPerturbation S.A fS m) {c : PolyfoldClass Z}
    (hS : (⟦S.toPolyfoldStructure⟧ : PolyfoldClass Z) = c)
    {f : p.X.Obj → X} (hf : p.X.X.PObj.IsScSmoothMap (manifoldMPolyfold I M h) f)
    (hinv : ∀ φ : p.X.Mor, f (p.X.X.src φ) = f (p.X.X.tgt φ)) {Gm : Z → X}
    (hGm : ∀ x, Gm (p.β (p.X.X.π x)) = f x) (hp : (⟦p⟧ : PolyfoldClass Z) = c)
    (hpS : p = S.toPolyfoldStructure) (τ : ManifoldForm I M (m + 1))
    (hτ : ManifoldForm.ContMDiffForm I ∞ τ)
    (L : TorusLattice E) [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (ε : ℝ) (G : S.A.X.OrbitSpace → M) (hGG : ∀ s, G s = h (Gm (S.γ s)))
    {K₀ : Set M} (hK₀ : IsClosed K₀) (hτ0 : ∀ q ∉ K₀, τ q = 0)
    (Φ : E × ℂ → S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)))
    (hΦm : ∀ K, MeasurableSet[borel (S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)))] K →
      MeasurableSet (Φ ⁻¹' K))
    (hΦeq : ∀ p q, Φ p = Φ q ↔ t4ziR p.2 = t4ziR q.2 ∧ -p.1 + q.1 ∈ L.Λ)
    (hsm : T4ziSmLoc P (ScForm.toStructure S.toPolyfoldStructure hS
      (ScMap.pullback (toTrivialScMap p (manifoldMPolyfold I M h) hf hinv hGm hp) (m + 1)
        (toScForm I M h τ hτ))) hm₀ ε Φ)
    (hphi : ∀ s : S.A.X.orbitSupp (fun z => (P.Λ (fS z) : ℚ)), G s.1 ∈ K₀ →
      ∃ e : E, ∃ κ ∈ Metric.closedBall (-1 : ℂ) (1 / 2), Φ (e, κ) = s)
    (hg : ∀ p, t4ziν L ε p ≠ 0 → G (Φ p).1 ∈ K₀) :
    P.integral (ScForm.toStructure S.toPolyfoldStructure hS
      (ScMap.pullback (toTrivialScMap p (manifoldMPolyfold I M h) hf hinv hGm hp) (m + 1)
        (toScForm I M h τ hτ))) =
      ε * (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) := by
  have hGc : Continuous G := by
    have h1 : Continuous Gm := by
      have := (ScMap.remark_16_1_9 (toTrivialScMap p (manifoldMPolyfold I M h) hf hinv hGm hp)).1
      rwa [toFun_toTrivialScMap] at this
    rw [show G = fun s => h (Gm (S.γ s)) from funext hGG]
    exact h.continuous.comp (h1.comp S.γ.continuous)
  subst hpS
  refine t4zi_integral_gen P _ L hm₀ ε G hGc hK₀ ?_ Φ hΦm hΦeq hsm hphi hg
  intro N hN y hy hγ α hα
  have hq : h (Gm (S.γ (S.A.X.π y))) ∉ K₀ := by rw [← hGG]; exact hγ
  exact t4zi_ev_eq_zero_of_rep h hf hinv hGm hp hS rfl τ hτ hN hy (hτ0 _ hq) hα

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

/-- **The representative `ω` of `ev^*τ`** on the model of the orientation `zsOr`. -/
abbrev t4ziω [Fact L.Cocompact] :=
  t4ziForm (OZ hor).a.S (toPolyfoldStructure_mem (OZ hor).a.hS) (EvZ) (Module.finrank ℝ E)
    (t4fTau L)

local notation "ωZ" => t4ziω L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The polyfold structure of the orientation model is the one on which `ev` is built. -/
theorem t4zi_rep_eq [Fact L.Cocompact] : (OZ hor).a.S.toPolyfoldStructure = gwRep (TF) (cZ) :=
  rfl

/-! ## 1. The parametrization `Φ` -/

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **`Φ(p) = Φ(q)` exactly when `t4ziR` agrees on the second factors and `q₁ − p₁ ∈ Λ`**
(`t4ziG_injOn`, `t4ziG_phi`, and the injectivity of `χ⁻¹`). -/
theorem t4ziPhi_eq_iff (p q : E × ℂ) :
    ΦZ p = ΦZ q ↔ t4ziR p.2 = t4ziR q.2 ∧ -p.1 + q.1 ∈ L.Λ := by
  constructor
  · intro h
    have hG := ((t4ziG_phi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor p).symm.trans
      (congrArg (fun s => GZ s.1) h)).trans
      (t4ziG_phi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor q)
    exact ⟨Subtype.ext (nodeU_chart_symm_injective (Prod.ext_iff.1 hG).2),
      (QuotientAddGroup.eq (s := L.Λ)).1 (Prod.ext_iff.1 hG).1⟩
  · rintro ⟨h1, h2⟩
    have hG := (t4ziG_phi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor p).trans
      ((Prod.ext ((QuotientAddGroup.eq (s := L.Λ)).2 h2)
        (congrArg (fun κ : torus4ΛStd => nodeU_chart.symm (κ : ℂ)) h1) :
          ((torusPi L p.1, nodeU_chart.symm (t4ziR p.2 : ℂ)) : TorusQ L × S2) =
            (torusPi L q.1, nodeU_chart.symm (t4ziR q.2 : ℂ))).trans
        (t4ziG_phi L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor q).symm)
    exact Subtype.ext (t4ziG_injOn L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor
      (ΦZ p).2 (ΦZ q).2 hG)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- `ε 1_D(e) b(κ) ≠ 0` puts `γ(Φ(e, κ))` in `χ⁻¹(B̄(−1, ½))`. -/
theorem t4zi_bump_mem [Fact L.Cocompact] (ε : ℝ) (p : E × ℂ) (hp : t4ziν L ε p ≠ 0) :
    GZ (ΦZ p).1 ∈ {q : TorusQ L × S2 | q.2 ∈ t4fK} := by
  have hb : t4γBump p.2 ≠ 0 := fun h0 => hp (by unfold t4ziν; rw [h0, mul_zero, mul_zero])
  have hκ := t4zi_mem_ball_of_bump hb
  change (GZ (ΦZ p).1).2 ∈ t4fK
  rw [t4ziG_phi]
  exact ⟨p.2, hκ, by rw [t4ziR_val (t4zi_mem_Λ hκ)]⟩

/-! ## 2. The local sheet formula -/

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The local sheet formula at the smooth constant maps of `Z_{0,4}(T^{2n})`, with sign `ε`**
(Definition 9.3.5, (9.21)): `T4ziSmLoc` for `Λ₀ ∘ ∂̄_J` with the inherited orientation, every
control pair, the form `ev^*τ` and `Φ(e, κ) = |(t4ziR κ, [ξ_e])|`.  The sheet is the image of
the sc-diffeomorphic sheet `(e, κ) ↦ (κ, [ξ_e])` near `(e₀, κ₀)`, and `ε` the sign of the frame
`(ξ_b, ∂κ)` against the orientation of `T̂`. -/
def T4ziSmLocal [Fact L.Cocompact] {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E) (ε : ℝ) :
    Prop :=
  ∀ {n U'}
    (hcc : (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)).1.ControlsCompactness n U'),
    T4ziSmLoc (t4ziP L hsq hskew As Gs δs h0s hmonos c₀ qs H0 hT k' δ' hδs hor hcc) (ωZ) hm₀ ε (ΦZ)

end GWMemoir

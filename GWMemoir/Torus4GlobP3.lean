import GWMemoir.Torus4GlobP1
import GWMemoir.Torus4Gamma4

/-!
# The nodal charts reach every constant map at `a = 0`: `T4γEndCover`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.3 and Theorem 1.12, for
the four-point family `GWMemoir.Torus4Glob` and the cross-ratio `γ` of
`GWMemoir.Torus4Gamma1`–`Torus4Gamma5`.

The constant section `η ≡ e` is a point `(0, e)` of the splicing core over `a = 0` (`π₀ = id`),
and it lies in `O_q` for `‖e‖` small (`cstScN` is linear on the finite-dimensional `E`).  Its
object is the constant map `π(φ_q(q) + e)` on `S² ⊔ S²` (`t4p_cst_obj_u`).  For a common-atlas
family `t4zFam c₀ qs`, the images `π(B(φ_{q_j}(q_j), ρ_j))` are open and contain `q_j`; when
they cover `T^{2n}`, every constant map is an object over `a = 0` (**`t4p_endCover`**).  On a
compact torus finitely many of them cover (**`t4p_exists_endCover`**).

* `t4pC0`, `t4p_eta_c0`, `t4p_exists_rad`: the point `(0, e)` of `O_q` and its section.
* `t4p_pi_c`: `π(φ_q(q)) = q`; `t4p_cst_obj_u`: the object at `(0, e)` is `π(φ_q(q) + e)`.
* `t4pRad`, `T4pCover`, **`t4p_endCover`**, **`t4p_exists_cover`**, **`t4p_exists_endCover`**,
  and **`t4p_sol_bijOn`**: `(ev₁, γ)` maps the solution set bijectively onto `T^{2n} × S²` for
  such a family.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

/-! ## 1. The constant sections over `a = 0` -/

section Cst

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  (q : Q) (J : AlmostComplexStructure E E)
  {A : SectionAtlas (E := E) twoSpheres (fun _ => nodeQ_c (E := E) q)} (hsm : NeckSmooth A)
  (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)
  {β : ℝ → ℝ} (hβ : Neck.IsCutoff β)

local notation "OQ" => saQCore q J hsm G δ h0 hmono hA hδ hδ0 hG hβ
local notation "CN" => cstScN J hsm G δ h0 hmono hA hδ hδ0 hG

/-- **The point `(0, e)` of `O_q`**, the constant section `η ≡ e` over `a = 0`. -/
def t4pC0 (e : E) (he : ‖CN e‖ < saQRad (E := E) q) : OQ :=
  ⟨(0, CN e), ⟨by
    change ‖(0 : ℂ)‖ < saA1 hG
    rw [norm_zero]
    exact saA1_pos hG, saProj_zero J hsm G δ h0 hmono hA hδ hδ0 hG hβ _⟩, he⟩

/-- **The section of `(0, e)` is the constant `e`.** -/
theorem t4p_eta_c0 (e : E) (he : ‖CN e‖ < saQRad (E := E) q) :
    saQEta (t4pC0 q J hsm G δ h0 hmono hA hδ hδ0 hG hβ e he) = fun _ => e :=
  t4z_eq_of_isRep (t4p_eta_cont _) continuous_const (saQEta_spec _).2.2.1
    (isRep_constBlocks A e)

/-- **The constants of norm `< ρ` lie in `O_q`.** -/
theorem t4p_exists_rad : ∃ ρ > 0, ∀ e : E, ‖e‖ < ρ → ‖CN e‖ < saQRad (E := E) q := by
  have hc : Continuous (CN) := LinearMap.continuous_of_finiteDimensional _
  obtain ⟨ρ, hρ, h⟩ := Metric.continuous_iff.1 hc 0 _ (saQRad_pos (E := E) q)
  refine ⟨ρ, hρ, fun e he => ?_⟩
  have := h e (by rwa [dist_zero_right])
  rwa [map_zero, dist_zero_right] at this

end Cst

/-! ## 2. The constant maps over `a = 0` in the torus -/

section Torus

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))

/-- `π(φ_q(q)) = q`. -/
lemma t4p_pi_c (q : TorusQ L) : torusPi L (nodeQ_c q) = q := by
  have h := torus4Node_exp L q 0
  rwa [nodeQ_exp_zero, add_zero, eq_comm] at h

/-- The constant sections of the nodal chart with the data `c`. -/
abbrev t4pCN (c : T4gNode L) :=
  cstScN (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
    c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG

/-- The point `(0, e)` of the nodal chart with the data `c`. -/
abbrev t4pC0T (c : T4gNode L) (e : E) (he : ‖t4pCN L hsq c e‖ < saQRad (E := E) c.q) :
    t4gOQ L hsq c :=
  t4pC0 c.q (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG
    Neck.isCutoff_stdCutoff e he

/-- **The object at `(0, e)` is the constant map `π(φ_q(q) + e)`.** -/
theorem t4p_cst_obj_u (c : T4gNode L) (e : E) (he : ‖t4pCN L hsq c e‖ < saQRad (E := E) c.q) :
    (saQObj (torusOmega L J₀ hsq hskew) (t4pC0T L hsq c e he)).u =
      fun _ => torusPi L (nodeQ_c c.q + e) := by
  have h0 : (t4pC0T L hsq c e he).1.1 = 0 := rfl
  unfold saQObj
  rw [dif_pos h0]
  change nodeQ_glued0 c.q (saQEta (t4pC0T L hsq c e he)) = _
  funext z
  have h := congrFun (torus4Node_glued0 L c.q (saQEta (t4pC0T L hsq c e he))) z
  rw [h, t4p_eta_c0]

variable (J₀) in
/-- A radius `ρ_c > 0` with `(0, e) ∈ O_q` for `‖e‖ < ρ_c`. -/
def t4pRad (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E) (c : T4gNode L) : ℝ :=
  (t4p_exists_rad c.q (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG).choose

lemma t4pRad_pos (c : T4gNode L) : 0 < t4pRad L J₀ hsq c :=
  (t4p_exists_rad c.q (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG).choose_spec.1

lemma t4pRad_spec (c : T4gNode L) {e : E} (he : ‖e‖ < t4pRad L J₀ hsq c) :
    ‖t4pCN L hsq c e‖ < saQRad (E := E) c.q :=
  (t4p_exists_rad c.q (torus4NodeJ J₀ hsq) c.hsm c.G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 c.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c.hG).choose_spec.2 e he

variable (J₀) in
/-- **The covering condition**: every point of `T^{2n}` is `π(φ_{q_j}(q_j) + e)` with
`‖e‖ < ρ_j`, `ρ_j` the radius of the moved datum `c₀` at `q_j`. -/
def T4pCover (c₀ : T4gNode L) {N : ℕ} (qs : Fin N → TorusQ L) : Prop :=
  ∀ x : TorusQ L, ∃ (j : Fin N) (e : E), ‖e‖ < t4pRad L J₀ hsq (c₀.t4zMove L (qs j)) ∧
    torusPi L (nodeQ_c (qs j) + e) = x

/-- **`T4γEndCover` for a common-atlas family whose balls cover the torus.** -/
theorem t4p_endCover (c₀ : T4gNode L) {N : ℕ} {qs : Fin N → TorusQ L}
    (hcov : T4pCover L J₀ hsq c₀ qs) : T4γEndCover L hsq hskew (t4zFam L c₀ qs) := by
  intro x
  obtain ⟨j, e, he, hx⟩ := hcov x
  have he' := t4pRad_spec L hsq (c₀.t4zMove L (qs j)) he
  exact ⟨j, t4pC0T L hsq (c₀.t4zMove L (qs j)) e he', rfl,
    (t4p_cst_obj_u L hsq hskew (c₀.t4zMove L (qs j)) e he').trans (funext fun _ => hx)⟩

/-- **On a compact torus finitely many points cover**, for every datum `c₀`. -/
theorem t4p_exists_cover [CompactSpace (TorusQ L)] (c₀ : T4gNode L) :
    ∃ (N : ℕ) (qs : Fin N → TorusQ L), T4pCover L J₀ hsq c₀ qs := by
  set W : TorusQ L → Set (TorusQ L) := fun q =>
    torusPi L '' Metric.ball (nodeQ_c q) (t4pRad L J₀ hsq (c₀.t4zMove L q))
  have hWo : ∀ q, IsOpen (W q) := fun q => torus_isOpenMap_pi L _ Metric.isOpen_ball
  have hWq : ∀ q, q ∈ W q := fun q =>
    ⟨nodeQ_c q, Metric.mem_ball_self (t4pRad_pos L hsq _), t4p_pi_c L q⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover W hWo
    fun x _ => mem_iUnion.2 ⟨x, hWq x⟩
  refine ⟨t.card, fun i => (t.equivFin.symm i).1, fun x => ?_⟩
  obtain ⟨q, hq, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨t.equivFin ⟨q, hq⟩, y - nodeQ_c q, ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
    rwa [Metric.mem_ball, dist_eq_norm] at hy
  · simp only [Equiv.symm_apply_apply, add_sub_cancel]

/-- **`T4γEndCover` on a compact torus**: for every datum `c₀` there are finitely many points
`q_j` such that the common-atlas family `t4zFam c₀ qs` reaches every constant map at `a = 0`. -/
theorem t4p_exists_endCover [CompactSpace (TorusQ L)] (c₀ : T4gNode L) :
    ∃ (N : ℕ) (qs : Fin N → TorusQ L), T4γEndCover L hsq hskew (t4zFam L c₀ qs) := by
  obtain ⟨N, qs, h⟩ := t4p_exists_cover L hsq c₀
  exact ⟨N, qs, t4p_endCover L hsq hskew c₀ h⟩

/-- **`|S| ≅ T^{2n} × M̄_{0,4}` on a compact torus**: for every datum `c₀` there are finitely many
points `q_j` such that, for the common-atlas family `t4zFam c₀ qs`, `(ev₁, γ)` maps the solution
set of `∂̄_{J₀}` bijectively onto `T^{2n} × S²` (`t4γ_sol_bijOn` with `T4γEndCover` proved). -/
theorem t4p_sol_bijOn [CompactSpace (TorusQ L)] {Q' : Type} [TopologicalSpace Q']
    [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
    (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
    (hmonos : StrictMono δs) (c₀ : T4gNode L) :
    ∃ (N : ℕ) (qs : Fin N → TorusQ L),
      BijOn (t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs))
        (t4γSol L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)) univ := by
  obtain ⟨N, qs, h⟩ := t4p_exists_endCover L hsq hskew c₀
  exact ⟨N, qs, t4γ_sol_bijOn L hsq hskew As δs h0s hmonos _ h⟩

end Torus

end GWMemoir

import GWMemoir.Torus4ZC1

/-!
# Gromov compactness on `Z_{0,4}(T^{2n})`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9: the
solution set of `∂̄_J` is compact; Remark 4.10) and Theorem 1.11 (the solution set is the set of
classes of `J`-holomorphic objects), for `Z = Z_{0,4}(T^{2n})`, genus `0`, four marked points,
class `0`, with the strong bundle `W → Z` over all charts of `GWMemoir.Torus4ZB5`.

No Gromov compactness theorem is needed: all solutions are constant maps
(`t4γ_hol_iff_const`), and `(ev₁, γ)` is injective on them (`t4γ_sol_injOn`).  The solution set
is the union of finitely many continuous images of compact sets: `(κ, e) ↦ |Ψ_sm(κ, [ξ_e])|`
on `K_ε × K` (`K + Λ = E`) and `(a, e) ↦ |Ψ_{s, j}(a, e)|` on `B̄_r × B̄_{ρ_j}`; every solution
is one of these points, by its cross-ratio (`t4zc_end_cases`) and its value (`T4zcCover`).

## What is formalized

* `t4zc_hol_of_zero`, `t4zc_zero_of_hol`: the chart section `g_i(z)` (`Dξ`, `fGlue`) vanishes
  exactly when the object `Ψ_i(z)` is `J₀`-holomorphic.
* **`t4zc_solutionSet`**: the solution set of `∂̄_J` on `Z` is `t4γSol`, the classes of the
  `J₀`-holomorphic objects (memoir Theorem 1.11).
* **`t4zc_gromovCompactness`**: Gromov compactness on `Z` for cocompact `Λ` and a family
  satisfying the closed covering condition `T4zcCover`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A positive number below finitely many positive numbers. -/
lemma t4zc_exists_pos_lt {N : ℕ} (f : Fin N → ℝ) (hf : ∀ j, 0 < f j) :
    ∃ r > 0, ∀ j, r < f j := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨1, one_pos, fun j => j.elim0⟩
  obtain ⟨j₀, -, hj₀⟩ := Finset.univ.exists_min_image f
    (Finset.univ_nonempty_iff.2 ⟨⟨0, hN⟩⟩)
  exact ⟨f j₀ / 2, half_pos (hf j₀), fun j =>
    (half_lt_self (hf j₀)).trans_le (hj₀ j (Finset.mem_univ _))⟩

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))

local notation "JT" => torusJ L J₀ hsq

/-! ## 1. The zeros of the chart sections are the holomorphic objects -/

/-- **A zero of the chart section is a `J₀`-holomorphic object**: on the smooth chart `Dξ = 0`
makes `ξ` constant (`torusLift_solution_iff`), on a nodal chart `fGlue(p) = 0` gives
`∂̄_{J₀} = 0` (`t4n_zeros_torus`). -/
theorem t4zc_hol_of_zero (i : Option (Fin 3 × Fin N))
    (z : (t4gZPsi L hsq hskew As δs h0s hmonos c i).O)
    (h : t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 i z = 0) :
    ((t4gZPsi L hsq hskew As δs h0s hmonos c i).obj z).1.IsHolomorphic (JT) := by
  rcases i with _ | ⟨s, j⟩
  · obtain ⟨κ, ξ, rfl⟩ := t4g_torus4O_mk z
    have h2 : crSc (JT) Gs δs h0s hmonos 0 ξ = 0 := congrArg (fun v => (Subtype.val v).down) h
    obtain ⟨e, rfl⟩ := (torusLift_solution_iff _ Gs δs h0s hmonos ξ).1 h2
    exact (t4γ_hol_iff_const L hsq hskew As δs h0s hmonos c _).2
      ⟨_, t4γSmCst_u (L := L) (hsq := hsq) (hskew := hskew) (As := As) (δs := δs) (h0s := h0s)
        (hmonos := hmonos) (c := c) κ e⟩
  · have hd := ((t4n_zeros_torus L J₀ hsq (torusOmega L J₀ hsq hskew) (c j).q
      (c j).hsm (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA
      nodeWeights_spec.2.2 nodeWeights_spec.1 (c j).hG (c j).h1
      (t4n_fillZerosSa L J₀ hsq (torusOmega L J₀ hsq hskew) (c j).q (c j).hsm (c j).G nodeWeights
          nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
          nodeWeights_spec.1 (c j).hG (c j).h1) z.down).2
      (congrArg (fun v => (Subtype.val v).down) h))
    exact fun y => congrFun hd y

/-- **At a `J₀`-holomorphic object the chart section vanishes** (`t4zb_hz0`). -/
theorem t4zc_zero_of_hol (i : Option (Fin 3 × Fin N))
    (z : (t4gZPsi L hsq hskew As δs h0s hmonos c i).O)
    (h : ((t4gZPsi L hsq hskew As δs h0s hmonos c i).obj z).1.IsHolomorphic (JT)) :
    t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322 i z = 0 :=
  t4zb_hz0 L hsq hskew As Gs δs h0s hmonos c hL h322 i z (funext h)

/-! ## 2. The solution set and its compactness -/

section Sol

variable (hT : T4zBTrans L hsq hskew As Gs δs h0s hmonos c hL h322)
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

local notation "FBZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "CZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos c hL h322 hT
local notation "IZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
local notation "DZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ'
local notation "RZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs
local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos c
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos c
local notation "SZT" => gwStructure (TF) (LF) (FBZ) (PZ) (CZ)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The zeros of the model functor `F = ∂̄_J` of `Z`** are the points `(i, z)` with
`Ψ_i(z)` `J₀`-holomorphic. -/
theorem t4zc_dbarFunctor_eq_zero_iff
    (x : ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).Obj) :
    dbarFunctor (FBZ) (PZ) (IZ) (DZ) (CZ) x =
        fiberZero ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).P x ↔
      ((t4gZPsi L hsq hskew As δs h0s hmonos c x.1.down).obj x.2).1.IsHolomorphic (JT) := by
  refine (mb_dbarFunctor_eq_zero_iff (t4zb_hcov L hsq hskew As δs h0s hmonos c hL h322)
    hT.choose (t4zb_hG L hsq hskew As δs h0s hmonos c hL h322)
    (t4zb_memS L hsq hskew As δs h0s hmonos c hL h322) hT.choose_spec.1
    (t4zbLabel L hsq hskew As δs h0s hmonos c) (t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322)
    hT.choose_spec.2 (t4zb_hz0 L hsq hskew As Gs δs h0s hmonos c hL h322)
    (t4zb_hz1 L hsq hskew As Gs δs h0s hmonos c hL h322) k' δ' x).trans ?_
  exact ⟨t4zc_hol_of_zero L hsq hskew As Gs δs h0s hmonos c hL h322 _ _,
    t4zc_zero_of_hol L hsq hskew As Gs δs h0s hmonos c hL h322 _ _⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Every `J₀`-holomorphic object is a zero of the model functor** on some chart. -/
theorem t4zc_exists_model (α : (t4gZCat L hsq hskew As δs h0s hmonos c).Obj)
    (hα : α.1.IsHolomorphic (JT)) :
    ∃ x : ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).Obj,
      dbarFunctor (FBZ) (PZ) (IZ) (DZ) (CZ) x =
        fiberZero ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).P x ∧
      (SZT).γ ((SZT).A.X.π x) = (t4gZCat L hsq hskew As δs h0s hmonos c).toGroupoidStr.π α := by
  have H := t4f_exists_chart L hsq hskew As δs h0s hmonos c α
  obtain ⟨i, H⟩ := H
  obtain ⟨z, H⟩ := H
  have hz := H.2
  rw [← hz] at hα ⊢
  exact ⟨⟨ULift.up i, z⟩, (t4zc_dbarFunctor_eq_zero_iff L hsq hskew As Gs δs h0s hmonos c hL h322
      hT k' δ' _).2 hα, rfl⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The solution set of `∂̄_J` on `Z_{0,4}(T^{2n})` is the set of classes of the
`J₀`-holomorphic objects** (memoir Theorem 1.11, p. 8; Definition 16.6.2). -/
theorem t4zc_solutionSet :
    (dbarSection (TF) (LF) (FBZ) (PZ) (IZ) (DZ) (CZ) (RZ)).1.solutionSet =
      t4γSol L hsq hskew As δs h0s hmonos c := by
  have h' : (dbarSection (TF) (LF) (FBZ) (PZ) (IZ) (DZ) (CZ) (RZ)).1.solutionSet = _ :=
    solutionSet_fredholmSectionOfFunctor (SZT) rfl _ (dbarFunctor_mem_fredholm (RZ))
  rw [h']
  ext z
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(t4gZPsi L hsq hskew As δs h0s hmonos c x.1.down).obj x.2,
      (t4zc_dbarFunctor_eq_zero_iff L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' x).1 hx, rfl⟩
  · intro hz
    obtain ⟨α, hα, hαz⟩ := hz
    have H := t4zc_exists_model L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' α hα
    obtain ⟨x, H⟩ := H
    exact ⟨x, H.1, H.2.trans hαz⟩

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **Gromov compactness on `Z_{0,4}(T^{2n})`** (memoir p. 9, Remark 4.10), for cocompact `Λ`,
`0 < δ₀` and a family of nodal charts satisfying the closed covering condition `T4zcCover`: the
solution set of `∂̄_J` is compact.  It is the union of the images of `K_ε × K` under
`(κ, e) ↦ |Ψ_sm(κ, [ξ_e])|` and of `B̄_r × B̄_{ρ_j}` under `(a, e) ↦ |Ψ_{s, j}(a, e)|`. -/
theorem t4zc_gromovCompactness [hc : Fact L.Cocompact] (hcov : T4zcCover L J₀ hsq c) :
    GromovCompactness (TF) (LF) (FBZ) (PZ) (IZ) (DZ) (CZ) (RZ) := by
  change IsCompact (dbarSection (TF) (LF) (FBZ) (PZ) (IZ) (DZ) (CZ) (RZ)).1.solutionSet
  rw [t4zc_solutionSet L hsq hskew As Gs δs h0s hmonos c hL h322 hT k' δ' hδs]
  let Γ : ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).Obj → _ :=
    fun x => (SZT).γ ((SZT).A.X.π x)
  have hΓ : Continuous Γ := (SZT).γ.continuous.comp (SZT).A.X.continuous_π
  have hmk : ∀ i : Option (Fin 3 × Fin N),
      Continuous fun z : (t4gZPsi L hsq hskew As δs h0s hmonos c i).O =>
        (⟨ULift.up i, z⟩ : ((ofProposition_3_39 (FBZ) (PZ)).modelSEP (CZ).Ψ).Obj) := fun i =>
    continuous_sigmaMk (σ := fun j : (CZ).ι =>
      ((ofProposition_3_39 (FBZ) (PZ)).modelBase (CZ).Ψ j).1.O) (i := ULift.up i)
  obtain ⟨K, hK, hKΛ⟩ := hc.out
  obtain ⟨ρ, hρ, hcovx⟩ := hcov
  obtain ⟨r, hr, hrj⟩ := t4zc_exists_pos_lt (fun j => saA2 (c j).hG) fun j => saA2_pos _
  obtain ⟨ε, hε, hend⟩ := t4zc_end_cases hr
  -- the smooth piece
  let Dsm : Set (ℂ × E) := t4zcK ε ×ˢ K
  have hDsm : IsCompact Dsm := (isCompact_t4zcK ε).prod hK
  let fsm : Dsm → (t4gZPsi L hsq hskew As δs h0s hmonos c none).O := fun p =>
    (⟨p.1.1, t4zcK_mem hε p.2.1⟩,
      ULift.up (QuotientAddGroup.mk (cstSc0 (A := As) δs h0s hmonos p.1.2)))
  have hfsm : Continuous fsm := by
    refine Continuous.prodMk ?_ ?_
    · exact (continuous_fst.comp continuous_subtype_val).subtype_mk _
    · exact continuous_uliftUp.comp (continuous_quot_mk.comp
        ((LinearMap.continuous_of_finiteDimensional (cstSc0 (A := As) δs h0s hmonos)).comp
          (continuous_snd.comp continuous_subtype_val)))
  -- the nodal pieces
  let Dn : Fin N → Set (ℂ × E) := fun j => closedBall 0 r ×ˢ closedBall 0 (ρ j)
  have hDn : ∀ j, IsCompact (Dn j) := fun j =>
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  let fn : ∀ (s : Fin 3) (j : Fin N), Dn j →
      (t4gZPsi L hsq hskew As δs h0s hmonos c (some (s, j))).O := fun _ j p =>
    ULift.up (t4zcPt L hsq (c j) p.1.1 p.1.2
      ((mem_closedBall_zero_iff.1 p.2.1).trans_lt (hrj j))
      ((mem_closedBall_zero_iff.1 p.2.2).trans_lt (hρ j)))
  have hfn : ∀ s j, Continuous (fn s j) := fun s j => by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    exact (continuous_fst.comp continuous_subtype_val).prodMk
      ((LinearMap.continuous_of_finiteDimensional (t4pCN L hsq (c j))).comp
        (continuous_snd.comp continuous_subtype_val))
  -- the objects of the pieces
  have hu_sm : ∀ p : Dsm, ((t4gZPsi L hsq hskew As δs h0s hmonos c none).obj (fsm p)).1.u =
      fun _ => torusPi L p.1.2 := fun p =>
    t4γSmCst_u (L := L) (hsq := hsq) (hskew := hskew) (As := As) (δs := δs) (h0s := h0s)
      (hmonos := hmonos) (c := c) ⟨p.1.1, t4zcK_mem hε p.2.1⟩ p.1.2
  have hu_n : ∀ s j (p : Dn j),
      ((t4gZPsi L hsq hskew As δs h0s hmonos c (some (s, j))).obj (fn s j p)).1.u =
        fun _ => torusPi L (nodeQ_c (c j).q + p.1.2) := fun s j p =>
    t4zc_obj_u hskew (c j) p.1.1 p.1.2 ((mem_closedBall_zero_iff.1 p.2.1).trans_lt (hrj j))
      ((mem_closedBall_zero_iff.1 p.2.2).trans_lt (hρ j))
  have hsol : ∀ (i : Option (Fin 3 × Fin N)) (z : (t4gZPsi L hsq hskew As δs h0s hmonos c i).O)
      (y : TorusQ L), ((t4gZPsi L hsq hskew As δs h0s hmonos c i).obj z).1.u = (fun _ => y) →
      Γ ⟨ULift.up i, z⟩ ∈ t4γSol L hsq hskew As δs h0s hmonos c ∧
        t4γEv1 L hsq hskew As δs h0s hmonos c (Γ ⟨ULift.up i, z⟩) = y := fun i z y hu =>
    ⟨⟨_, (t4γ_hol_iff_const L hsq hskew As δs h0s hmonos c _).2 ⟨y, hu⟩, rfl⟩, by
      change ((t4gZPsi L hsq hskew As δs h0s hmonos c i).obj z).1.u _ = y
      rw [hu]⟩
  have heq : t4γSol L hsq hskew As δs h0s hmonos c =
      range (fun p => Γ ⟨ULift.up none, fsm p⟩) ∪
        ⋃ sj : Fin 3 × Fin N, range (fun p => Γ ⟨ULift.up (some sj), fn sj.1 sj.2 p⟩) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨α, hα, rfl⟩
      let x₀ := t4γEv1Obj L hsq hskew As δs h0s hmonos c α
      let w := t4γObj L hsq hskew As δs h0s hmonos c α
      have hmemα : (t4gZCat L hsq hskew As δs h0s hmonos c).toGroupoidStr.π α ∈
          t4γSol L hsq hskew As δs h0s hmonos c := ⟨α, hα, rfl⟩
      rcases hend w with ⟨hw, h1, h2, h3⟩ | ⟨s, a, ha, hsa⟩
      · obtain ⟨e, he, hle⟩ := hKΛ (torusLift L x₀)
        let p : Dsm := ⟨(nodeU_chart w, e), ⟨h1, h2, h3⟩, he⟩
        obtain ⟨hm, hev⟩ := hsol none (fsm p) _ (hu_sm p)
        refine Or.inl ⟨p, t4γ_sol_injOn hm hmemα (Prod.ext ?_ ?_)⟩
        · refine hev.trans ?_
          change torusPi L e = x₀
          rw [← torus_pi_lift L x₀, eq_comm, ← sub_eq_zero, ← map_sub, torus_pi_eq_zero_iff]
          exact hle
        · change t4γObj L hsq hskew As δs h0s hmonos c
            ((t4gZPsi L hsq hskew As δs h0s hmonos c none).obj (fsm p)) = w
          rw [t4γ_sm]
          exact nodeSa_chi_symm_chi hw
      · obtain ⟨j, e, he, hx⟩ := hcovx x₀
        let p : Dn j := ⟨(a, e), mem_closedBall_zero_iff.2 ha.le, mem_closedBall_zero_iff.2 he⟩
        obtain ⟨hm, hev⟩ := hsol (some (s, j)) (fn s j p) _ (hu_n s j p)
        refine Or.inr (mem_iUnion.2 ⟨(s, j), p, t4γ_sol_injOn hm hmemα (Prod.ext ?_ ?_)⟩)
        · exact hev.trans hx
        · change t4γObj L hsq hskew As δs h0s hmonos c
            ((t4gZPsi L hsq hskew As δs h0s hmonos c (some (s, j))).obj (fn s j p)) = w
          rw [t4γ_node]
          exact hsa
    · rintro _ (⟨p, rfl⟩ | hx)
      · exact (hsol none (fsm p) _ (hu_sm p)).1
      · obtain ⟨⟨s, j⟩, p, rfl⟩ := mem_iUnion.1 hx
        exact (hsol (some (s, j)) (fn s j p) _ (hu_n s j p)).1
  rw [heq]
  have := isCompact_iff_compactSpace.1 hDsm
  refine (isCompact_range (hΓ.comp ((hmk none).comp hfsm))).union
    (isCompact_iUnion fun sj => ?_)
  have := isCompact_iff_compactSpace.1 (hDn sj.2)
  exact isCompact_range (hΓ.comp ((hmk (some sj)).comp (hfn sj.1 sj.2)))

end Sol

end GWMemoir

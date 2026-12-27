import SFT.Orientation.ProductKernel

/-!
# The splitting of the tangent space at a face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8.

Let `T` be the tangent space at a building with several floors, `K` the space of the forms. The variations `v ∈ V` which keep the interfaces give the vectors `D v ∈ T`; they are the hyperplane `ρ = 0`. Each variation has a part `D_p v ∈ T_p` on the pieces, and each form `w ∈ K` a restriction `n_p w ∈ K_p` to the pieces and values
`n_z w` on the trivial cylinders. The linearized operators `S : T → K` of the branches of a perturbation satisfy

* `n_p (S (D v)) = S_p (D_p v)`, with the operators `S_p` of the branches at the pieces;
* `n_z (S (D v)) = Y v`, the derivative of the unperturbed values on the cylinders, which is the same for all branches.

* `BlockData`: these data; `BlockData.Related`: the two equations.
* `BlockData.TC`, `BlockData.KC`: the variations which are constant on the pieces, and the forms which vanish on the pieces.
* `FaceBlock`: coordinates `a : T ≅ ℝ × (T_p × T_C)`, `g : K ≅ K_p × K_C` and an operator `L_C : T_C → K_C` which is onto.
* **`FaceBlock.apply`**: in these coordinates every related operator `S` is `S_p ⊕ L_C` next to one column.
* **`BlockData.nonempty_faceBlock`**: such coordinates exist, for every vector `h` with `ρ h = 1`, if for one related pair `S_p` is onto and `ker S` is of finite dimension. They are chosen before the other operators.
* `BlockData.conditions_of_bijective`: the conditions on `D`, `D_p`, `ρ` in `BlockData` hold if `S_p` is bijective and `ker S` is a line, for one related pair.
* `FaceBlock.bijective_LC_iff`: `L_C` is an isomorphism if and only if no variation is constant on the pieces and has constant values on the cylinders.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Function Module Topology

noncomputable section

namespace SFT

/-- The variations of a building with their parts on the pieces, and the forms with their restrictions to the pieces and their values on the trivial cylinders. -/
structure BlockData (V T K Tp Kp Z : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup K] [NormedSpace ℝ K] [NormedAddCommGroup Tp] [NormedSpace ℝ Tp] [NormedAddCommGroup Kp] [NormedSpace ℝ Kp]
    [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] where
  /-- The vector of a variation. -/
  D : V →L[ℝ] T
  /-- The part of a variation on the pieces. -/
  Dp : V →L[ℝ] Tp
  /-- The derivative of the values on the trivial cylinders. -/
  Y : V →ₗ[ℝ] Z
  /-- The restriction of a form to the pieces. -/
  np : K →L[ℝ] Kp
  /-- The values of a form on the trivial cylinders. -/
  nz : K →L[ℝ] Z
  /-- The coordinate which vanishes on the variations. -/
  ρ : T →L[ℝ] ℝ
  range_D : ∀ t, ρ t = 0 ↔ ∃ v, D v = t
  Dp_zero : ∀ v, D v = 0 → Dp v = 0
  inj : ∀ w, np w = 0 → nz w = 0 → w = 0
  onto : ∀ τ w, ∃ v, Dp v = τ ∧ Y v = nz w

variable {V T K Tp Kp Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup Tp] [NormedSpace ℝ Tp] [CompleteSpace Tp] [NormedAddCommGroup Kp] [NormedSpace ℝ Kp] [CompleteSpace Kp] [AddCommGroup Z] [Module ℝ Z] [TopologicalSpace Z] [T1Space Z]

namespace BlockData

variable (𝔅 : BlockData V T K Tp Kp Z)

/-- **`S` restricts to `S_p`**, and its values on the trivial cylinders are the unperturbed ones. -/
def Related (S : T →L[ℝ] K) (Sp : Tp →L[ℝ] Kp) : Prop := ∀ v, 𝔅.np (S (𝔅.D v)) = Sp (𝔅.Dp v) ∧ 𝔅.nz (S (𝔅.D v)) = 𝔅.Y v

/-- The vectors of the variations which are constant on the pieces. -/
def TC : Submodule ℝ T := (LinearMap.ker (𝔅.Dp : V →ₗ[ℝ] Tp)).map (𝔅.D : V →ₗ[ℝ] T)

/-- The forms which vanish on the pieces. -/
def KC : Submodule ℝ K := LinearMap.ker (𝔅.np : K →ₗ[ℝ] Kp)

/-- The vectors of the variations which are constant on the pieces and on the trivial cylinders, to first order. -/
def constVec : Submodule ℝ T := (LinearMap.ker (𝔅.Dp : V →ₗ[ℝ] Tp) ⊓ LinearMap.ker 𝔅.Y).map (𝔅.D : V →ₗ[ℝ] T)

theorem mem_TC {t : T} : t ∈ 𝔅.TC ↔ ∃ v, 𝔅.Dp v = 0 ∧ 𝔅.D v = t := Iff.rfl

theorem mem_KC {w : K} : w ∈ 𝔅.KC ↔ 𝔅.np w = 0 := Iff.rfl

theorem ρ_D (v : V) : 𝔅.ρ (𝔅.D v) = 0 := (𝔅.range_D _).2 ⟨v, rfl⟩

theorem Dp_congr {v v' : V} (h : 𝔅.D v = 𝔅.D v') : 𝔅.Dp v = 𝔅.Dp v' :=
  sub_eq_zero.1 ((map_sub 𝔅.Dp v v').symm.trans (𝔅.Dp_zero _ (by rw [map_sub, h, sub_self])))

/-- The hyperplane of the variations. -/
abbrev N : Submodule ℝ T := LinearMap.ker (𝔅.ρ : T →ₗ[ℝ] ℝ)

instance : CompleteSpace 𝔅.N := (ContinuousLinearMap.isClosed_ker 𝔅.ρ).completeSpace_coe

instance : CompleteSpace 𝔅.KC := (ContinuousLinearMap.isClosed_ker 𝔅.np).completeSpace_coe

/-- The part on the pieces, as an operator on the hyperplane. -/
theorem exists_part : ∃ P : 𝔅.N →L[ℝ] Tp, ∀ v, P ⟨𝔅.D v, 𝔅.ρ_D v⟩ = 𝔅.Dp v := by
  let q : V →L[ℝ] 𝔅.N := 𝔅.D.codRestrict 𝔅.N 𝔅.ρ_D
  have hq : Surjective q := fun n => Exists.imp (fun v hv => Subtype.ext hv) ((𝔅.range_D n.1).1 n.2)
  have hqm : IsQuotientMap q := (q.isOpenMap hq).isQuotientMap q.continuous hq
  choose s hs using hq
  have key : ∀ v, 𝔅.Dp (s (q v)) = 𝔅.Dp v := fun v => 𝔅.Dp_congr (congrArg Subtype.val (hs (q v)))
  refine ⟨⟨⟨⟨fun n => 𝔅.Dp (s n), fun m n => ?_⟩, fun c n => ?_⟩, ?_⟩, key⟩
  · rw [← map_add]
    refine 𝔅.Dp_congr (congrArg Subtype.val (?_ : q _ = q _))
    rw [hs, map_add, hs, hs]
  · rw [RingHom.id_apply, ← map_smul]
    refine 𝔅.Dp_congr (congrArg Subtype.val (?_ : q _ = q _))
    rw [hs, map_smul, hs]
  · refine hqm.continuous_iff.2 (𝔅.Dp.continuous.congr fun v => (key v).symm)

/-- `T_C` is a closed subspace. -/
instance : CompleteSpace 𝔅.TC := by
  obtain ⟨P, hP⟩ := 𝔅.exists_part
  have h1 : (𝔅.TC : Set T) = Subtype.val '' (LinearMap.ker (P : 𝔅.N →ₗ[ℝ] Tp) : Set 𝔅.N) := by
    ext t
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨⟨𝔅.D v, 𝔅.ρ_D v⟩, (hP v).trans hv, rfl⟩
    · rintro ⟨⟨_, hn⟩, hk, rfl⟩
      obtain ⟨v, rfl⟩ := (𝔅.range_D _).1 hn
      exact ⟨v, (hP v).symm.trans hk, rfl⟩
  have h2 : IsClosed (𝔅.TC : Set T) := by
    rw [h1]
    exact (ContinuousLinearMap.isClosed_ker 𝔅.ρ).isClosedEmbedding_subtypeVal.isClosedMap _ (ContinuousLinearMap.isClosed_ker P)
  exact h2.completeSpace_coe

end BlockData

/-- **Coordinates at a face.** `a : T ≅ ℝ × (T_p × T_C)` and `g : K ≅ K_p × K_C`, with an operator `L_C : T_C → K_C` which is onto. The first coordinate is `ρ`, the vector `h` is `(1, 0)`, and `a (D v)` has the part `D_p v` on the pieces; the forms with the values `0` on the cylinders are `K_p × 0`, and `L_C` has the values of the variations on
the cylinders. -/
structure FaceBlock (𝔅 : BlockData V T K Tp Kp Z) (h : T) where
  /-- The coordinates of the vectors. -/
  a : T ≃L[ℝ] ℝ × (Tp × 𝔅.TC)
  /-- The coordinates of the forms. -/
  g : K ≃L[ℝ] Kp × 𝔅.KC
  /-- The operator over the trivial cylinders. -/
  LC : 𝔅.TC →L[ℝ] 𝔅.KC
  a_h : a h = (1, 0)
  a_fst : ∀ t, (a t).1 = 𝔅.ρ t
  a_part : ∀ v, (a (𝔅.D v)).2.1 = 𝔅.Dp v
  a_TC : ∀ t : 𝔅.TC, a t.1 = (0, (0, t))
  /-- The complement of `T_C` consists of variations with constant values on the cylinders. -/
  a_symm : ∀ τ, ∃ v, 𝔅.D v = a.symm (0, (τ, 0)) ∧ 𝔅.Dp v = τ ∧ 𝔅.Y v = 0
  g_part : ∀ w, (g w).1 = 𝔅.np w
  g_KC : ∀ w : 𝔅.KC, g w.1 = (0, w)
  g_symm : ∀ ω, 𝔅.nz (g.symm (ω, 0)) = 0
  LC_value : ∀ v (hv : 𝔅.Dp v = 0), 𝔅.nz (LC ⟨𝔅.D v, v, hv, rfl⟩).1 = 𝔅.Y v
  LC_surj : Surjective LC

namespace FaceBlock

variable {𝔅 : BlockData V T K Tp Kp Z} {h : T} (𝔉 : FaceBlock 𝔅 h)

/-- **Every related operator is `S_p ⊕ L_C` next to one column.** Nothing is assumed about `S h`. -/
theorem apply {S : T →L[ℝ] K} {Sp : Tp →L[ℝ] Kp} (hS : 𝔅.Related S Sp) (t : T) : 𝔉.g (S t) = (𝔉.a t).1 • 𝔉.g (S h) + (Sp (𝔉.a t).2.1, 𝔉.LC (𝔉.a t).2.2) := by
  obtain ⟨⟨c, τ, e⟩, rfl⟩ := 𝔉.a.symm.surjective t
  rw [𝔉.a.apply_symm_apply]
  obtain ⟨v, hv, hvp, hvY⟩ := 𝔉.a_symm τ
  obtain ⟨u, hu, hue⟩ := e.2
  have e1 : 𝔉.a.symm (c, (τ, e)) = c • h + (𝔅.D v + e.1) := by
    apply 𝔉.a.injective
    rw [𝔉.a.apply_symm_apply, map_add, map_add, map_smul, 𝔉.a_h, hv, 𝔉.a.apply_symm_apply, 𝔉.a_TC]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp
  have e2 : S (𝔅.D v) = 𝔉.g.symm (Sp τ, 0) := by
    refine sub_eq_zero.1 (𝔅.inj _ ?_ ?_)
    · rw [map_sub, (hS v).1, ← 𝔉.g_part (𝔉.g.symm _), 𝔉.g.apply_symm_apply, hvp, sub_self]
    · rw [map_sub, (hS v).2, 𝔉.g_symm, hvY, sub_self]
  have e3 : S e.1 = (𝔉.LC e).1 := by
    have h4 : e = ⟨𝔅.D u, u, hu, rfl⟩ := Subtype.ext hue.symm
    refine sub_eq_zero.1 (𝔅.inj _ ?_ ?_)
    · rw [map_sub, 𝔅.mem_KC.1 (𝔉.LC e).2, h4, (hS u).1, show 𝔅.Dp u = 0 from hu, map_zero, sub_self]
    · rw [map_sub, h4, (hS u).2, 𝔉.LC_value u hu, sub_self]
  rw [e1, map_add, map_add, map_smul, map_add, map_smul, map_add, e2, e3, 𝔉.g.apply_symm_apply, 𝔉.g_KC]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp

/-- The kernel of `L_C`: the variations which are constant on the pieces and on the cylinders. -/
theorem LC_eq_zero_iff (t : 𝔅.TC) : 𝔉.LC t = 0 ↔ t.1 ∈ 𝔅.constVec := by
  obtain ⟨_, u, hu, rfl⟩ := t
  have h1 := 𝔉.LC_value u hu
  constructor
  · intro h2
    refine ⟨u, ⟨hu, ?_⟩, rfl⟩
    refine h1.symm.trans (Eq.trans (congrArg (fun w : 𝔅.KC => 𝔅.nz w.1) h2) (map_zero _))
  · rintro ⟨v, ⟨hv, hvY⟩, hvu⟩
    have h3 : (⟨𝔅.D u, u, hu, rfl⟩ : 𝔅.TC) = ⟨𝔅.D v, v, hv, rfl⟩ := Subtype.ext hvu.symm
    refine Subtype.ext (𝔅.inj _ (𝔉.LC _).2 ?_)
    refine (congrArg (fun t : 𝔅.TC => 𝔅.nz (𝔉.LC t).1) h3).trans ((𝔉.LC_value v hv).trans hvY)

/-- **`L_C` is an isomorphism if and only if no variation is constant on the pieces and on the cylinders.** -/
theorem bijective_LC_iff : Bijective 𝔉.LC ↔ 𝔅.constVec = ⊥ := by
  rw [Bijective, and_iff_left 𝔉.LC_surj, injective_iff_map_eq_zero]
  refine ⟨fun h2 => (Submodule.eq_bot_iff _).2 ?_, fun h2 t ht => ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact congrArg Subtype.val (h2 ⟨𝔅.D v, v, hv.1, rfl⟩ ((𝔉.LC_eq_zero_iff _).2 ⟨v, hv, rfl⟩))
  · have h3 := (𝔉.LC_eq_zero_iff t).1 ht
    rw [h2, Submodule.mem_bot] at h3
    exact Subtype.ext h3

end FaceBlock

namespace BlockData

variable (𝔅 : BlockData V T K Tp Kp Z)

/-- A continuous section of an operator which is onto on a closed subspace, with a kernel of finite dimension there. -/
theorem exists_section {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] (P : X →L[ℝ] W) (M : Submodule ℝ X) (hM : IsClosed (M : Set X)) (hs : ∀ w, ∃ m ∈ M, P m = w)
    (hf : FiniteDimensional ℝ ↥(LinearMap.ker ((P.comp M.subtypeL : M →L[ℝ] W) : M →ₗ[ℝ] W))) : ∃ σ : W →L[ℝ] X, (∀ w, P (σ w) = w) ∧ ∀ w, σ w ∈ M := by
  have : CompleteSpace M := hM.completeSpace_coe
  let P' : M →L[ℝ] W := P.comp M.subtypeL
  obtain ⟨C, hC, hcompl⟩ := (Submodule.ClosedComplemented.of_finiteDimensional (LinearMap.ker (P' : M →ₗ[ℝ] W))).exists_isClosed_isCompl
  have : CompleteSpace C := hC.completeSpace_coe
  have hb : Bijective (P'.comp C.subtypeL) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun c hc => ?_, fun w => ?_⟩
    · exact Subtype.ext ((Submodule.disjoint_def.1 hcompl.disjoint) c.1 hc c.2)
    · obtain ⟨m, hm, rfl⟩ := hs w
      obtain ⟨k, hk, c, hc, hkc⟩ := Submodule.mem_sup.1 (hcompl.sup_eq_top ▸ Submodule.mem_top : (⟨m, hm⟩ : M) ∈ LinearMap.ker (P' : M →ₗ[ℝ] W) ⊔ C)
      refine ⟨⟨c, hc⟩, ?_⟩
      have h1 : P' (k + c) = P' ⟨m, hm⟩ := congrArg P' hkc
      rw [map_add, show P' k = 0 from hk, zero_add] at h1
      exact h1
  let e := ContinuousLinearEquiv.ofBijective (P'.comp C.subtypeL) (LinearMap.ker_eq_bot.2 hb.1) (LinearMap.range_eq_top.2 hb.2)
  exact ⟨(M.subtypeL.comp C.subtypeL).comp (e.symm : W →L[ℝ] C), fun w => e.apply_symm_apply w, fun w => ((e.symm w).1).2⟩

/-- **The coordinates exist**, for every `h` with `ρ h = 1`, if there is one related pair `S₀`, `S₀_p` such that `S₀_p` is onto and `ker S₀` is of finite dimension. -/
theorem nonempty_faceBlock {S₀ : T →L[ℝ] K} {Sp₀ : Tp →L[ℝ] Kp} (h₀ : 𝔅.Related S₀ Sp₀) (hs : Surjective Sp₀) (hf : FiniteDimensional ℝ (LinearMap.ker (S₀ : T →ₗ[ℝ] K))) {h : T} (hh : 𝔅.ρ h = 1) : Nonempty (FaceBlock 𝔅 h) := by
  obtain ⟨P, hP⟩ := 𝔅.exists_part
  have hDN : ∀ n : 𝔅.N, ∃ v, 𝔅.D v = n.1 := fun n => (𝔅.range_D n.1).1 n.2
  have hP' : ∀ (n : 𝔅.N) v, 𝔅.D v = n.1 → P n = 𝔅.Dp v := fun n v hv => by rw [← hP v]; exact congrArg P (Subtype.ext hv.symm)
  -- the section over the pieces, for the vectors
  let M : Submodule ℝ 𝔅.N := LinearMap.ker (((𝔅.nz.comp S₀).comp 𝔅.N.subtypeL : 𝔅.N →L[ℝ] Z) : 𝔅.N →ₗ[ℝ] Z)
  have hM : IsClosed (M : Set 𝔅.N) := (isClosed_singleton (x := (0 : Z))).preimage ((𝔅.nz.comp S₀).comp 𝔅.N.subtypeL).continuous
  obtain ⟨σ, hσ, hσM⟩ := exists_section P M hM (fun τ => by
    obtain ⟨v, hv, hvY⟩ := 𝔅.onto τ 0
    refine ⟨⟨𝔅.D v, 𝔅.ρ_D v⟩, ?_, (hP v).trans hv⟩
    exact (h₀ v).2.trans (hvY.trans (map_zero _))) (by
    refine Module.Finite.of_injective (N := LinearMap.ker (S₀ : T →ₗ[ℝ] K))
      ((𝔅.N.subtype ∘ₗ M.subtype ∘ₗ Submodule.subtype _).codRestrict _ fun k => ?_) fun k k' e => ?_
    · obtain ⟨v, hv⟩ := hDN k.1.1
      have h1 : 𝔅.Dp v = 0 := (hP' k.1.1 v hv).symm.trans k.2
      refine 𝔅.inj _ ?_ k.1.2
      change 𝔅.np (S₀ k.1.1.1) = 0
      rw [← hv, (h₀ v).1, h1, map_zero]
    · exact Subtype.ext (Subtype.ext (Subtype.ext (show k.1.1.1 = k'.1.1.1 from congrArg (fun z : LinearMap.ker (S₀ : T →ₗ[ℝ] K) => z.1) e))))
  -- the section over the pieces, for the forms
  obtain ⟨s, hs1, hs2⟩ := exists_section 𝔅.np (LinearMap.ker (𝔅.nz : K →ₗ[ℝ] Z)) ((isClosed_singleton (x := (0 : Z))).preimage 𝔅.nz.continuous) (fun ω => by
    obtain ⟨τ, rfl⟩ := hs ω
    obtain ⟨v, hv, hvY⟩ := 𝔅.onto τ 0
    exact ⟨S₀ (𝔅.D v), (h₀ v).2.trans (hvY.trans (map_zero _)), (h₀ v).1.trans (by rw [hv])⟩) (by
    let q : ↥(LinearMap.ker (𝔅.nz : K →ₗ[ℝ] Z)) →L[ℝ] Kp := 𝔅.np.comp (LinearMap.ker (𝔅.nz : K →ₗ[ℝ] Z)).subtypeL
    have : Subsingleton ↥(LinearMap.ker (q : ↥(LinearMap.ker (𝔅.nz : K →ₗ[ℝ] Z)) →ₗ[ℝ] Kp)) := by
      refine subsingleton_of_forall_eq 0 fun k => Subtype.ext (Subtype.ext (𝔅.inj _ ?_ ?_))
      · exact LinearMap.mem_ker.1 k.2
      · exact LinearMap.mem_ker.1 k.1.2
    infer_instance)
  have hTC : ∀ n : 𝔅.N, P n = 0 ↔ n.1 ∈ 𝔅.TC := fun n => by
    constructor
    · intro h1
      obtain ⟨v, hv⟩ := hDN n
      exact ⟨v, (hP' n v hv).symm.trans h1, hv⟩
    · rintro ⟨v, hv, hvn⟩
      exact (hP' n v hvn).trans hv
  have hTCN : 𝔅.TC ≤ 𝔅.N := by rintro _ ⟨v, -, rfl⟩; exact 𝔅.ρ_D v
  -- the projection to the hyperplane
  let π : T →L[ℝ] 𝔅.N := (ContinuousLinearMap.id ℝ T - 𝔅.ρ.smulRight h).codRestrict 𝔅.N fun t => by
    change 𝔅.ρ (t - 𝔅.ρ t • h) = 0
    rw [map_sub, map_smul, hh, smul_eq_mul, mul_one, sub_self]
  have hπ : ∀ t, (π t).1 = t - 𝔅.ρ t • h := fun t => rfl
  have hπN : ∀ n : 𝔅.N, π n.1 = n := fun n => Subtype.ext (by rw [hπ, show 𝔅.ρ n.1 = 0 from n.2, zero_smul, sub_zero])
  let κ : T →L[ℝ] 𝔅.TC := (𝔅.N.subtypeL.comp (π - (σ.comp P).comp π)).codRestrict 𝔅.TC fun t => by
    refine (hTC (π t - σ (P (π t)))).1 ?_
    rw [map_sub, hσ, sub_self]
  have hκ : ∀ t, (κ t).1 = (π t).1 - (σ (P (π t))).1 := fun t => rfl
  let a : T ≃L[ℝ] ℝ × (Tp × 𝔅.TC) := ContinuousLinearEquiv.equivOfInverse (𝔅.ρ.prod ((P.comp π).prod κ))
    ((ContinuousLinearMap.fst ℝ ℝ _).smulRight h + (𝔅.N.subtypeL.comp (σ.comp (ContinuousLinearMap.fst ℝ Tp 𝔅.TC)) + 𝔅.TC.subtypeL.comp (ContinuousLinearMap.snd ℝ Tp 𝔅.TC)).comp (ContinuousLinearMap.snd ℝ ℝ _))
    (fun t => by
      change 𝔅.ρ t • h + ((σ (P (π t))).1 + (κ t).1) = t
      rw [hκ, hπ]; abel)
    (fun q => by
      obtain ⟨c, τ, e⟩ := q
      change (𝔅.ρ (c • h + ((σ τ).1 + e.1)), (P (π (c • h + ((σ τ).1 + e.1))), κ (c • h + ((σ τ).1 + e.1)))) = (c, (τ, e))
      have h1 : 𝔅.ρ (c • h + ((σ τ).1 + e.1)) = c := by
        rw [map_add, map_add, map_smul, hh, show 𝔅.ρ (σ τ).1 = 0 from (σ τ).2, show 𝔅.ρ e.1 = 0 from hTCN e.2, smul_eq_mul, mul_one, add_zero, add_zero]
      have h2 : π (c • h + ((σ τ).1 + e.1)) = σ τ + ⟨e.1, hTCN e.2⟩ := Subtype.ext (by rw [hπ, h1]; change _ = (σ τ).1 + e.1; abel)
      have h3 : P (π (c • h + ((σ τ).1 + e.1))) = τ := by rw [h2, map_add, hσ, (hTC ⟨e.1, hTCN e.2⟩).2 e.2, add_zero]
      refine Prod.ext h1 (Prod.ext h3 (Subtype.ext ?_))
      change (κ _).1 = e.1
      rw [hκ, h3, h2]
      change (σ τ).1 + e.1 - (σ τ).1 = e.1
      abel)
  have ha : ∀ t, a t = (𝔅.ρ t, (P (π t), κ t)) := fun t => rfl
  let κ' : K →L[ℝ] 𝔅.KC := (ContinuousLinearMap.id ℝ K - s.comp 𝔅.np).codRestrict 𝔅.KC fun w => by
    change 𝔅.np (w - s (𝔅.np w)) = 0
    rw [map_sub, hs1, sub_self]
  have hκ' : ∀ w, (κ' w).1 = w - s (𝔅.np w) := fun w => rfl
  let g : K ≃L[ℝ] Kp × 𝔅.KC := ContinuousLinearEquiv.equivOfInverse (𝔅.np.prod κ') (s.comp (ContinuousLinearMap.fst ℝ Kp 𝔅.KC) + 𝔅.KC.subtypeL.comp (ContinuousLinearMap.snd ℝ Kp 𝔅.KC))
    (fun w => by change s (𝔅.np w) + (κ' w).1 = w; rw [hκ']; abel)
    (fun q => by
      obtain ⟨ω, k⟩ := q
      change (𝔅.np (s ω + k.1), κ' (s ω + k.1)) = (ω, k)
      have h1 : 𝔅.np (s ω + k.1) = ω := by rw [map_add, hs1, show 𝔅.np k.1 = 0 from k.2, add_zero]
      exact Prod.ext h1 (Subtype.ext (by change (κ' _).1 = k.1; rw [hκ', h1]; abel)))
  let LC : 𝔅.TC →L[ℝ] 𝔅.KC := (S₀.comp 𝔅.TC.subtypeL).codRestrict 𝔅.KC fun t => by
    obtain ⟨_, v, hv, rfl⟩ := t
    exact (h₀ v).1.trans ((congrArg Sp₀ hv).trans (map_zero _))
  refine ⟨⟨a, g, LC, ?_, fun t => rfl, fun v => ?_, fun t => ?_, fun τ => ?_, fun w => rfl, fun w => ?_, fun ω => ?_, fun v hv => (h₀ v).2, fun w => ?_⟩⟩
  · have h1 : π h = 0 := Subtype.ext (by rw [hπ, hh, one_smul, sub_self]; rfl)
    rw [ha, hh, h1, map_zero]
    exact Prod.ext rfl (Prod.ext rfl (Subtype.ext (by change (κ h).1 = 0; rw [hκ, h1, map_zero, map_zero, sub_self])))
  · exact (congrArg P (hπN ⟨𝔅.D v, 𝔅.ρ_D v⟩)).trans (hP v)
  · have h1 : π t.1 = ⟨t.1, hTCN t.2⟩ := hπN ⟨t.1, hTCN t.2⟩
    have h2 : P (π t.1) = 0 := by rw [h1]; exact (hTC ⟨t.1, hTCN t.2⟩).2 t.2
    rw [ha]
    exact Prod.ext (hTCN t.2) (Prod.ext h2 (Subtype.ext (by rw [hκ, h2, map_zero, h1]; exact sub_zero _)))
  · obtain ⟨v, hv⟩ := hDN (σ τ)
    have h1 : a.symm (0, (τ, 0)) = (σ τ).1 := by
      change (0 : ℝ) • h + ((σ τ).1 + (0 : T)) = _
      rw [zero_smul, zero_add, add_zero]
    refine ⟨v, hv.trans h1.symm, (hP' _ v hv).symm.trans (hσ τ), ?_⟩
    rw [← (h₀ v).2, hv]
    exact hσM τ
  · refine Prod.ext w.2 (Subtype.ext ?_)
    change (κ' w.1).1 = w.1
    rw [hκ', show 𝔅.np w.1 = 0 from w.2, map_zero, sub_zero]
  · change 𝔅.nz (s ω + (0 : K)) = 0
    rw [add_zero]
    exact hs2 ω
  · obtain ⟨v, hv, hvY⟩ := 𝔅.onto 0 w.1
    refine ⟨⟨𝔅.D v, v, hv, rfl⟩, Subtype.ext (sub_eq_zero.1 (𝔅.inj _ ?_ ?_))⟩
    · change 𝔅.np (S₀ (𝔅.D v) - w.1) = 0
      rw [map_sub, (h₀ v).1, hv, map_zero, show 𝔅.np w.1 = 0 from w.2, sub_self]
    · change 𝔅.nz (S₀ (𝔅.D v) - w.1) = 0
      rw [map_sub, (h₀ v).2, hvY, sub_self]

/-- **The conditions on the variations from one related pair**, if the operator `S_p` at the pieces is bijective, the kernel of `S` is a line, and `ρ ≠ 0` vanishes on the variations: the variations are the hyperplane `ρ = 0`, `D v = 0` gives `D_p v = 0`, and a variation which is constant on the pieces and on the cylinders is `0`. -/
theorem conditions_of_bijective {V T K Tp Kp Z : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup T] [Module ℝ T] [AddCommGroup K] [Module ℝ K] [AddCommGroup Tp] [Module ℝ Tp] [AddCommGroup Kp] [Module ℝ Kp] [AddCommGroup Z] [Module ℝ Z] (D : V →ₗ[ℝ] T) (Dp : V →ₗ[ℝ] Tp)
    (Y : V →ₗ[ℝ] Z) (np : K →ₗ[ℝ] Kp) (nz : K →ₗ[ℝ] Z) (ρ : T →ₗ[ℝ] ℝ) (S : T →ₗ[ℝ] K) (Sp : Tp →ₗ[ℝ] Kp) (hS : ∀ v, np (S (D v)) = Sp (Dp v) ∧ nz (S (D v)) = Y v) (inj : ∀ w, np w = 0 → nz w = 0 → w = 0)
    (onto : ∀ τ w, ∃ v, Dp v = τ ∧ Y v = nz w) (hSp : Bijective Sp) (hD : ∀ v, ρ (D v) = 0) {h : T} (hh : ρ h ≠ 0) (hk : finrank ℝ (LinearMap.ker S) = 1) :
    (∀ t, ρ t = 0 ↔ ∃ v, D v = t) ∧ (∀ v, D v = 0 → Dp v = 0) ∧ ∀ v, Dp v = 0 → Y v = 0 → D v = 0 := by
  have hs : ∀ w, ∃ v, S (D v) = w := fun w => by
    obtain ⟨τ, hτ⟩ := hSp.2 (np w)
    obtain ⟨v, hv, hvY⟩ := onto τ w
    exact ⟨v, sub_eq_zero.1 (inj _ (by rw [map_sub, (hS v).1, hv, hτ, sub_self]) (by rw [map_sub, (hS v).2, hvY, sub_self]))⟩
  -- the kernel is not in the hyperplane
  obtain ⟨v₀, hv₀⟩ := hs (S h)
  let k : LinearMap.ker S := ⟨h - D v₀, by rw [LinearMap.mem_ker, map_sub, hv₀, sub_self]⟩
  have hρk : ρ k.1 ≠ 0 := by
    change ρ (h - D v₀) ≠ 0
    rwa [map_sub, hD, sub_zero]
  have hk0 : k ≠ 0 := fun e => hρk (by rw [e]; exact map_zero ρ)
  have hinj : ∀ t, S t = 0 → ρ t = 0 → t = 0 := fun t ht hρ => by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' k hk0).1 hk ⟨t, ht⟩
    have h1 : c • k.1 = t := congrArg Subtype.val hc
    rw [← h1, map_smul, smul_eq_mul] at hρ
    rw [← h1, (mul_eq_zero.1 hρ).resolve_right hρk, zero_smul]
  refine ⟨fun t => ⟨fun ht => ?_, ?_⟩, fun v hv => hSp.1 ?_, fun v hv hvY => hinj _ (inj _ ?_ ?_) (hD v)⟩
  · obtain ⟨v, hv⟩ := hs (S t)
    exact ⟨v, sub_eq_zero.1 (hinj _ (by rw [map_sub, hv, sub_self]) (by rw [map_sub, hD, ht, sub_self]))⟩
  · rintro ⟨v, rfl⟩
    exact hD v
  · rw [← (hS v).1, hv, map_zero, map_zero, map_zero]
  · rw [(hS v).1, hv, map_zero]
  · rw [(hS v).2, hvY]

end BlockData

end SFT

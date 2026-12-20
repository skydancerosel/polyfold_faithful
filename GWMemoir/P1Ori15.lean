import GWMemoir.P1Ori12
import Polyfold.Chapter6.DetBundle

/-!
# Continuity of the complex orientation of `det` along complex linear Fredholm operators

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.11 = Theorem 4.6
(p. 101: the natural orientation of `Z̄_{0,3}(ℙ¹, [ℙ¹])` is induced by the complex
orientations of the determinants of the complex linear parts of the linearizations), and
HWZ, *Polyfold and Fredholm Theory I*, §6.4–6.6 (the line bundle `DET(E, F)`; Lemma 6.5.1,
Proposition 6.4.10, Proposition 6.5.4, Proposition 6.5.8).

`GWMemoir.P1Ori12` defines the complex orientation `p1orcDet T` of `det(T)` for a linear map `T`
commuting with complex structures `J_E`, `J_F`.  This file shows that it is **continuous in
`DET(E, F)`**: along any set `C` of Fredholm operators commuting with `J_E`, `J_F`, the rays
`p1orcDet S` (`S ∈ C`) form an orientation of the line bundle `DET` restricted to `C`
(`p1ord_isLineOrientation`, `p1ordLineOri`).

The steps follow the construction of the topology of `DET(E, F)` (`Polyfold.LocalDetChart`):

1. **Complex chart data** (`p1ord_exists_jChart`): at a Fredholm `T` with `T J_E = J_F T` there is
   a local determinant chart `(T, P, Y, ε)` with `P J_F = J_F P` and `J_E Y ⊆ Y`.  `P` and the
   projection onto `ker(P T)` along `Y` are obtained by averaging any continuous projection `Q` onto
   a `J`-invariant subspace: `(Q − J Q J) / 2` (`p1ord_exists_jproj`).
2. **The kernel trivialization is complex linear** (`p1ord_ySol_J`, `p1ord_kerMap_J`):
   `k ↦ k + y(k, S)` commutes with `J_E` for `S` in the ball commuting with `J_E`, `J_F`.
3. **`γ^P_S` preserves complex orientations** (`p1ord_gamma`): the isomorphism
   `γ^P_T : det(T) → det(P T)` of the exact sequence
   `0 → ker T → ker(P T) → F / R(P) → coker T → 0` (all maps complex linear) carries the complex
   orientation of `det(T)` to that of `det(P T)`: complex bases `a`, `d` of `ker T`, `coker T`,
   completed by complex vectors `b` and lifted by complex vectors `c`, give the wedges of formula
   (91), and the real family of a concatenation is the concatenation of the real families
   (`p1ord_re_append`).
4. **The frame of `DET(T, P, ε)` has a constant sign against the complex orientation**
   (`p1ord_frame`): `p1orcDet(P S) = [t · ω(S)]` for one `t` on the whole ball, since the
   kernel frame is the image of a chosen basis of `ker(P T)` under the complex linear
   `k ↦ k + y(k, S)`, and the cokernel frame is a chosen basis of `F / R(P)`.
5. Hence `p1orcDet S = [(γ^P_S)⁻¹(t · ω(S))]`, a continuous nowhere-vanishing section in the
   trivialization `γ_(T,P,ε)` (`p1ord_ray_coordInv`), and the rays form an orientation.

## Main results

* `p1ordDet`: `p1orcDet` for a bounded operator; `p1ordDet_eq` (from complex bases);
* `p1ord_exists_jproj`, `p1ord_exists_jGoodProj`, `P1ordJChart`, **`p1ord_exists_jChart`**;
* `p1ord_ySol_J`, **`p1ord_kerMap_J`**;
* **`p1ord_gamma`** (`γ^P_T` maps `p1orcDet T` to `p1orcDet (P T)`);
* **`p1ord_frame`**, `p1ord_ray_coordInv`;
* `p1ordOri`, **`p1ord_isLineOrientation`**, `p1ordLineOri`;
* `p1ord_ori_example`: the hypotheses hold for `E = F = ℂ`, `J = i`, `C = {id}`.
-/

set_option linter.style.haveILetI false

open Module TensorProduct Bundle Topology Set Polyfold

noncomputable section

namespace GWMemoir

/-! ## 1. Real families of concatenated complex families -/

/-- **The real family of `x ++ y` is the concatenation of the real families**:
`(x₁, J x₁, …, y₁, J y₁, …)`, after `n·2 + m·2 = (n + m)·2`. -/
theorem p1ord_re_append {V : Type*} [AddCommGroup V] [Module ℝ V] (J : Module.End ℝ V) {n m : ℕ}
    (x : Fin n → V) (y : Fin m → V) :
    Fin.append (p1orcRe J x) (p1orcRe J y) =
      p1orcRe J (Fin.append x y) ∘ Fin.cast (by ring : n * 2 + m * 2 = (n + m) * 2) := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Function.comp_apply]
    simp only [p1orcRe]
    have e : finProdFinEquiv.symm (Fin.cast (by ring : n * 2 + m * 2 = (n + m) * 2)
        (Fin.castAdd (m * 2) i)) =
        (Fin.castAdd m (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2) := by
      apply finProdFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [finProdFinEquiv_apply_val]
      have := Nat.div_add_mod (i : ℕ) 2
      omega
    rw [e, Fin.append_left]
  · rw [Fin.append_right, Function.comp_apply]
    simp only [p1orcRe]
    have e : finProdFinEquiv.symm (Fin.cast (by ring : n * 2 + m * 2 = (n + m) * 2)
        (Fin.natAdd (n * 2) i)) =
        (Fin.natAdd n (finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2) := by
      apply finProdFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      ext
      simp [finProdFinEquiv_apply_val]
      have := Nat.div_add_mod (i : ℕ) 2
      omega
    rw [e, Fin.append_right]


/-! ## 2. Projections commuting with a complex structure -/

section Proj

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A continuous projection onto a `J`-invariant complemented subspace commuting with `J`**:
`(Q − J Q J) / 2` for a continuous projection `Q` onto `M`. -/
theorem p1ord_exists_jproj (J : F →L[ℝ] F) (hJ : ∀ v, J (J v) = -v) (M : Submodule ℝ F)
    (hM : ∀ x ∈ M, J x ∈ M) (h : M.ClosedComplemented) :
    ∃ P : F →L[ℝ] F, P ∘L P = P ∧ LinearMap.range (P : F →ₗ[ℝ] F) = M ∧
      (∀ x, P (J x) = J (P x)) ∧ ∀ x ∈ M, P x = x := by
  obtain ⟨f, hf⟩ := h
  set P₀ : F →L[ℝ] F := M.subtypeL ∘L f
  have h0m : ∀ x, P₀ x ∈ M := fun x => (f x).2
  have h0f : ∀ x ∈ M, P₀ x = x := fun x hx => congrArg Subtype.val (hf ⟨x, hx⟩)
  set P : F →L[ℝ] F := (1 / 2 : ℝ) • (P₀ - J ∘L P₀ ∘L J)
  have hPa : ∀ x, P x = (1 / 2 : ℝ) • (P₀ x - J (P₀ (J x))) := fun x => rfl
  have hm : ∀ x, P x ∈ M := fun x => by
    rw [hPa]
    exact M.smul_mem _ (M.sub_mem (h0m x) (hM _ (h0m _)))
  have hf' : ∀ x ∈ M, P x = x := fun x hx => by
    rw [hPa, h0f x hx, h0f _ (hM x hx), hJ, sub_neg_eq_add, ← two_smul ℝ x, smul_smul]
    norm_num
  refine ⟨P, ?_, ?_, ?_, hf'⟩
  · ext x
    exact hf' _ (hm x)
  · refine le_antisymm ?_ fun x hx => ⟨x, hf' x hx⟩
    rintro _ ⟨x, rfl⟩
    exact hm x
  · intro x
    rw [hPa, hPa, hJ, map_neg, map_smul, map_sub, hJ, map_neg, sub_neg_eq_add, sub_neg_eq_add,
      add_comm]

end Proj

/-! ## 3. Local determinant charts with complex data -/

section Chart

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {JE : E →L[ℝ] E} {JF : F →L[ℝ] F}

omit [CompleteSpace E] [CompleteSpace F] in
/-- **A good left projection commuting with `J_F`** for a Fredholm `T` commuting with `J_E`, `J_F`:
the projection onto `R(T)` (a `J_F`-invariant closed subspace of finite codimension) along a
`J_F`-invariant complement. -/
theorem p1ord_exists_jGoodProj (hJF : ∀ v, JF (JF v) = -v) {T : E →L[ℝ] F} (hT : T.IsFredholm)
    (hTJ : ∀ v, T (JE v) = JF (T v)) :
    ∃ P, IsGoodLeftProj T P ∧ ∀ y, P (JF y) = JF (P y) := by
  obtain ⟨P, hPP, hR, hPJ, hPid⟩ := p1ord_exists_jproj JF hJF (LinearMap.range (T : E →ₗ[ℝ] F))
    (by rintro _ ⟨x, rfl⟩; exact ⟨JE x, hTJ x⟩) hT.closedComplemented_range
  have hPT : P ∘L T = T := by
    ext x
    exact hPid _ ⟨x, rfl⟩
  refine ⟨P, ⟨hPP, ?_, ?_⟩, hPJ⟩
  · rw [hR]
    exact hT.finite_coker
  · rw [hPT, hR]

/-- **Complex data of a local determinant chart** `(T, P, Y, ε)`: `T` and `P` commute with the
complex structures and `Y` is `J_E`-invariant. -/
structure P1ordJChart (c : LocalDetChart E F) (JE : E →L[ℝ] E) (JF : F →L[ℝ] F) : Prop where
  hT : ∀ v, c.T (JE v) = JF (c.T v)
  hP : ∀ y, c.P (JF y) = JF (c.P y)
  hY : ∀ y ∈ c.Y, JE y ∈ c.Y

/-- **Every Fredholm operator commuting with `J_E`, `J_F` is the centre of a local determinant
chart with complex data** (Lemma 6.5.1 of HWZ for a good left projection commuting with `J_F` and
the `J_E`-invariant complement `Y = ker Q` of `ker(P T)`, `Q` a projection onto `ker(P T)`
commuting with `J_E`). -/
theorem p1ord_exists_jChart (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v)
    {T : E →L[ℝ] F} (hT : T.IsFredholm) (hTJ : ∀ v, T (JE v) = JF (T v)) :
    ∃ c : LocalDetChart E F, c.T = T ∧ P1ordJChart c JE JF := by
  obtain ⟨P, hP, hPJ⟩ := p1ord_exists_jGoodProj hJF hT hTJ
  have := (hP.isFredholm_comp hT).finite_ker
  have hKJ : ∀ x ∈ LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F),
      JE x ∈ LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F) := fun x hx => by
    have hx' : P (T x) = 0 := hx
    change P (T (JE x)) = 0
    rw [hTJ, hPJ, hx', map_zero]
  obtain ⟨Q, hQQ, hQR, hQJ, -⟩ := p1ord_exists_jproj JE hJE _ hKJ
    (Submodule.ClosedComplemented.of_finiteDimensional _)
  have hQi : IsIdempotentElem Q := hQQ
  have hY := ContinuousLinearMap.IsIdempotentElem.isTopCompl hQi
  rw [hQR] at hY
  obtain ⟨ε, hε, h⟩ := lemma_6_5_1 hP hY
  refine ⟨⟨T, hT, P, hP, _, hY, ε, hε, fun S hS => (h S hS).1, fun S hS => (h S hS).2⟩, rfl,
    ⟨hTJ, hPJ, fun y hy => ?_⟩⟩
  change Q (JE y) = 0
  have hy' : Q y = 0 := hy
  rw [hQJ, hy', map_zero]

end Chart


/-! ## 4. `γ^P_T` preserves complex orientations -/

section Gamma

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {JE : E →L[ℝ] E} {JF : F →L[ℝ] F}

/-- `J² = -1` as an endomorphism. -/
theorem p1ord_sq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : V →L[ℝ] V}
    (hJ : ∀ v, J (J v) = -v) : (J : V →ₗ[ℝ] V) * (J : V →ₗ[ℝ] V) = -1 :=
  LinearMap.ext fun v => by simp [hJ]

omit [CompleteSpace E] [CompleteSpace F] in
/-- `P T` commutes with the complex structures when `T` and `P` do. -/
theorem p1ord_comp_J {P : F →L[ℝ] F} {T : E →L[ℝ] F} (hTJ : ∀ v, T (JE v) = JF (T v))
    (hPJ : ∀ y, P (JF y) = JF (P y)) : ∀ v, (P ∘L T) (JE v) = JF ((P ∘L T) v) := fun v => by
  simp [hTJ, hPJ]

omit [CompleteSpace E] [CompleteSpace F] in
/-- **The complex orientation of `det(T)`** for a bounded operator `T` commuting with complex
structures `J_E`, `J_F` (`p1orcDet` of `GWMemoir.P1Ori12`). -/
def p1ordDet (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (T : E →L[ℝ] F)
    (hTJ : ∀ v, T (JE v) = JF (T v)) [FiniteDimensional ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))] :
    Module.Ray ℝ (fredholmDet T) :=
  p1orcDet (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (T : E →ₗ[ℝ] F) hTJ
    (p1ord_sq hJE) (p1ord_sq hJF)

omit [CompleteSpace E] [CompleteSpace F] in
/-- `p1ordDet` is the ray of `(a ∧ J a) ⊗ (d ∧ J d)*` for complex bases `a`, `d` of the kernel and
of the cokernel. -/
theorem p1ordDet_eq (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (T : E →L[ℝ] F)
    (hTJ : ∀ v, T (JE v) = JF (T v)) [FiniteDimensional ℝ (LinearMap.ker (T : E →ₗ[ℝ] F))]
    [FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F))] {n l : ℕ}
    {a : Fin n → LinearMap.ker (T : E →ₗ[ℝ] F)} {d : Fin l → F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)}
    (ha : P1orcBasis (p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
      (T : E →ₗ[ℝ] F) hTJ) a)
    (hd : P1orcBasis (p1orcCokJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
      (T : E →ₗ[ℝ] F) hTJ) d) :
    p1ordDet hJE hJF T hTJ = rayOfNeZero ℝ
      (wedge (p1orcRe (p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
        (T : E →ₗ[ℝ] F) hTJ) a) ha.2 ⊗ₜ
        dualVec (wedge (p1orcRe (p1orcCokJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
          (T : E →ₗ[ℝ] F) hTJ) d) hd.2))
      (tmul_ne_zero_of_ne_zero ((wedge_ne_zero_iff _).2 ha.1)
        (dualVec_ne_zero finrank_maxPow ((wedge_ne_zero_iff _).2 hd.1))) :=
  p1orcDet_eq (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (T : E →ₗ[ℝ] F) hTJ
    (p1ord_sq hJE) (p1ord_sq hJF) ha hd

set_option maxSynthPendingDepth 1 in -- the instance problems of the wedges stay shallow
/-- **`γ^P_T` preserves complex orientations**: for a Fredholm `T` and a good left projection
`P ∈ Π_T`, both commuting with the complex structures, the isomorphism
`γ^P_T : det(T) → det(P T)` (Proposition 6.4.10 of HWZ) maps the complex orientation of `det(T)`
to the complex orientation of `det(P T)`. -/
theorem p1ord_gamma (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) {T : E →L[ℝ] F}
    {P : F →L[ℝ] F} (hT : T.IsFredholm) (hP : IsGoodLeftProj T P)
    (hTJ : ∀ v, T (JE v) = JF (T v)) (hPJ : ∀ y, P (JF y) = JF (P y)) :
    haveI := hT.finite_ker
    haveI : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hT.finite_coker
    haveI := (hP.isFredholm_comp hT).finite_ker
    haveI := (hP.isFredholm_comp hT).finite_coker
    Module.Ray.map (gammaProj hT hP) (p1ordDet hJE hJF T hTJ) =
      p1ordDet hJE hJF (P ∘L T) (p1ord_comp_J hTJ hPJ) := by
  have := hT.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hT.finite_coker
  have := (hP.isFredholm_comp hT).finite_ker
  have := (hP.isFredholm_comp hT).finite_coker
  have := hP.finite_coker
  have hPTJ := p1ord_comp_J hTJ hPJ
  let JK := p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (T : E →ₗ[ℝ] F) hTJ
  let JC := p1orcCokJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F)) (T : E →ₗ[ℝ] F) hTJ
  let JW := p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
    ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F) hPTJ
  let JCW := p1orcCokJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
    ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F) hPTJ
  let JR := p1orcCokJ (JE := (JF : F →ₗ[ℝ] F)) (JF := (JF : F →ₗ[ℝ] F)) (P : F →ₗ[ℝ] F) hPJ
  have hjJ : ∀ v, projSeqJ T P (JK v) = JW (projSeqJ T P v) := fun v => rfl
  let JQ := p1orcCokJ (projSeqJ T P) hjJ
  have hphiJ : ∀ v, projSeqPhi T P (JW v) = JR (projSeqPhi T P v) := fun v => by
    change Submodule.Quotient.mk (T (JE v)) = Submodule.Quotient.mk (JF (T v))
    rw [hTJ]
  have hpiJ : ∀ x, projSeqPi (T := T) hP.isProj (JR x) = JC (projSeqPi hP.isProj x) := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H y =>
      change Submodule.Quotient.mk (JF y - P (JF y)) = Submodule.Quotient.mk (JF (y - P y))
      rw [hPJ, map_sub]
  have hcokJ : ∀ x, (cokerCompEquiv hP).symm (JR x) = JCW ((cokerCompEquiv hP).symm x) := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H y => rfl
  obtain ⟨n, a, ha⟩ := p1orc_exists_basis (p1orcKerJ_sq _ hTJ (p1ord_sq hJE))
  obtain ⟨l, d, hd⟩ := p1orc_exists_basis (p1orcCokJ_sq _ hTJ (p1ord_sq hJF))
  obtain ⟨m, q, hq⟩ :=
    p1orc_exists_basis (p1orcCokJ_sq _ hjJ (p1orcKerJ_sq _ hPTJ (p1ord_sq hJE)))
  choose b hb using fun i => Submodule.Quotient.mk_surjective _ (q i)
  choose c hc using fun i => (proposition_6_4_10 hP).2.2.2 (d i)
  have eJ : ⇑(projSeqJ T P) ∘ p1orcRe JK a = p1orcRe JW (⇑(projSeqJ T P) ∘ a) :=
    p1orcRe_map _ hjJ a
  have eQ : (Submodule.Quotient.mk ∘ p1orcRe JW b :
      Fin (m * 2) → _ ⧸ LinearMap.range (projSeqJ T P)) = p1orcRe JQ q := by
    rw [show q = Submodule.Quotient.mk ∘ b from funext fun i => (hb i).symm]
    exact p1orcRe_map ((LinearMap.range (projSeqJ T P)).mkQ) (fun v => rfl) b
  have ePi : ⇑(projSeqPi (T := T) hP.isProj) ∘ p1orcRe JR c = p1orcRe JC d := by
    rw [p1orcRe_map _ hpiJ c]
    congr 1
    exact funext hc
  have ePhi : ⇑(projSeqPhi T P) ∘ p1orcRe JW b = p1orcRe JR (⇑(projSeqPhi T P) ∘ b) :=
    p1orcRe_map _ hphiJ b
  have hli : LinearIndependent ℝ
      (Fin.append (⇑(projSeqJ T P) ∘ p1orcRe JK a) (p1orcRe JW b)) := by
    have h1 : LinearIndependent ℝ (fun i => (⟨projSeqJ T P (p1orcRe JK a i),
        LinearMap.mem_range_self _ _⟩ : LinearMap.range (projSeqJ T P))) :=
      ha.li.map' (projSeqJ T P).rangeRestrict (by
        rw [LinearMap.ker_rangeRestrict]
        exact LinearMap.ker_eq_bot.2 (proposition_6_4_10 hP).1)
    have h2 := h1.sumElim_of_quotient (p1orcRe JW b) (by rw [eQ]; exact hq.li)
    have e : Fin.append (⇑(projSeqJ T P) ∘ p1orcRe JK a) (p1orcRe JW b) =
        Sum.elim (fun i => ((⟨projSeqJ T P (p1orcRe JK a i), LinearMap.mem_range_self _ _⟩ :
          LinearMap.range (projSeqJ T P)) : LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)))
          (p1orcRe JW b) ∘ finSumFinEquiv.symm := by
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
    rw [e]
    exact h2.comp _ finSumFinEquiv.symm.injective
  have hn : n * 2 = finrank ℝ (LinearMap.ker (T : E →ₗ[ℝ] F)) := ha.card
  have hl : l * 2 = finrank ℝ (F ⧸ LinearMap.range (T : E →ₗ[ℝ] F)) := hd.card
  have hj : n * 2 + m * 2 = finrank ℝ (LinearMap.ker ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)) := by
    have e1 := Submodule.finrank_quotient_add_finrank (LinearMap.range (projSeqJ T P))
    have e2 := LinearMap.finrank_range_of_inj (proposition_6_4_10 hP).1
    have e3 := hq.card
    omega
  have hC' : l * 2 + m * 2 = finrank ℝ (F ⧸ LinearMap.range (P : F →ₗ[ℝ] F)) :=
    (projSeq hP).finrank_eq_of_families hn hl hj
  have hC : l * 2 + m * 2 =
      finrank ℝ (F ⧸ LinearMap.range ((P ∘L T : E →L[ℝ] F) : E →ₗ[ℝ] F)) :=
    hC'.trans (cokerCompEquiv hP).finrank_eq.symm
  have hli2 : LinearIndependent ℝ
      (Fin.append (p1orcRe JR c) (⇑(projSeqPhi T P) ∘ p1orcRe JW b)) :=
    FourTermExact.linearIndependent_append_lift (S := projSeq hP) ha.li hn hd.li hl hli hj
      (fun i => congrFun ePi i) hC'
  let A := Fin.append (⇑(projSeqJ T P) ∘ a) b
  let D := ⇑(cokerCompEquiv hP).symm ∘ Fin.append c (⇑(projSeqPhi T P) ∘ b)
  have e1 : Fin.append (⇑(projSeqJ T P) ∘ p1orcRe JK a) (p1orcRe JW b) =
      p1orcRe JW A ∘ Fin.cast (by ring : n * 2 + m * 2 = (n + m) * 2) := by
    rw [eJ, p1ord_re_append]
  have e2 : ⇑(cokerCompEquiv hP).symm ∘
      Fin.append (p1orcRe JR c) (⇑(projSeqPhi T P) ∘ p1orcRe JW b) =
      p1orcRe JCW D ∘ Fin.cast (by ring : l * 2 + m * 2 = (l + m) * 2) := by
    have := p1orcRe_map (J := JR) (J' := JCW) ((cokerCompEquiv hP).symm : _ →ₗ[ℝ] _)
      (fun x => hcokJ x)
      (Fin.append c (⇑(projSeqPhi T P) ∘ b))
    simp only [LinearEquiv.coe_coe] at this
    rw [ePhi, p1ord_re_append, ← Function.comp_assoc, this]
  have hA : P1orcBasis JW A := by
    refine ⟨?_, by rw [← hj]; ring⟩
    have h := hli
    rw [e1] at h
    exact (linearIndependent_equiv (finCongr (by ring : n * 2 + m * 2 = (n + m) * 2))).1 h
  have hD : P1orcBasis JCW D := by
    refine ⟨?_, by rw [← hC]; ring⟩
    have h := LinearIndependent.map' hli2 (cokerCompEquiv hP).symm.toLinearMap
      (cokerCompEquiv hP).symm.ker
    simp only [LinearEquiv.coe_coe] at h
    rw [e2] at h
    exact (linearIndependent_equiv (finCongr (by ring : l * 2 + m * 2 = (l + m) * 2))).1 h
  have key := gammaProj_wedge_tmul hT hP ha.li hn hd.li hl hli hj (fun i => congrFun ePi i) hC
  rw [p1ordDet_eq hJE hJF T hTJ ha hd, Module.Ray.map_apply,
    p1ordDet_eq hJE hJF (P ∘L T) hPTJ hA hD, ray_eq_iff]
  have w1 : wedge (Fin.append (⇑(projSeqJ T P) ∘ p1orcRe JK a) (p1orcRe JW b)) hj =
      wedge (p1orcRe JW A) hA.2 :=
    (congrArg (fun v => wedge v hj) e1).trans (wedge_cast _ hA.2 _)
  have w2 : wedge (⇑(cokerCompEquiv hP).symm ∘
      Fin.append (p1orcRe JR c) (⇑(projSeqPhi T P) ∘ p1orcRe JW b)) hC =
      wedge (p1orcRe JCW D) hD.2 :=
    (congrArg (fun v => wedge v hC) e2).trans (wedge_cast _ hD.2 _)
  refine (congrArg (fun z => SameRay ℝ z _) (key.trans ?_)).mpr SameRay.rfl
  exact congrArg₂ (fun x y => x ⊗ₜ[ℝ] dualVec y) w1 w2

end Gamma


/-! ## 5. The frames of a chart with complex data -/

section Frame

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {JE : E →L[ℝ] E} {JF : F →L[ℝ] F}

omit [CompleteSpace E] [CompleteSpace F] in
/-- **`y(·, S)` commutes with `J_E`** for `S` in the ball commuting with the complex structures:
`(P S|_Y)⁻¹` is complex linear since `P S|_Y` is and `Y` is `J_E`-invariant. -/
theorem p1ord_ySol_J {c : LocalDetChart E F} (hc : P1ordJChart c JE JF) {S : E →L[ℝ] F}
    (hS : ‖S - c.T‖ < c.ε) (hSJ : ∀ v, S (JE v) = JF (S v)) (x : E) :
    c.ySol S (JE x) = JE (c.ySol S x) := by
  obtain ⟨u, hu_def⟩ : ∃ u, u = ContinuousLinearMap.inverse (projRestrict c.P S c.Y)
      (c.projComp S x) := ⟨_, rfl⟩
  have hu : c.P (S (u : E)) = c.P (S x) := by
    rw [hu_def]
    exact c.proj_apply_inverse S hS _
  have hmem : JE (u : E) ∈ c.Y := hc.hY _ u.2
  have h1 : c.projComp S (JE x) = projRestrict c.P S c.Y ⟨JE u, hmem⟩ := by
    apply Subtype.ext
    simp only [LocalDetChart.coe_projComp_apply, coe_projRestrict_apply]
    rw [hSJ, hc.hP, hSJ, hc.hP, hu]
  have h2 : ContinuousLinearMap.inverse (projRestrict c.P S c.Y) (c.projComp S (JE x)) =
      ⟨JE u, hmem⟩ := by
    rw [h1, c.inverse_projRestrict_apply S hS]
  simp only [LocalDetChart.ySol, neg_apply, ContinuousLinearMap.comp_apply,
    Submodule.subtypeL_apply]
  rw [h2, ← hu_def, map_neg]

omit [CompleteSpace E] [CompleteSpace F] in
/-- **The trivialization `k ↦ k + y(k, S)` of the kernel bundle commutes with `J_E`.** -/
theorem p1ord_kerMap_J {c : LocalDetChart E F} (hc : P1ordJChart c JE JF) {S : E →L[ℝ] F}
    (hS : ‖S - c.T‖ < c.ε) (hSJ : ∀ v, S (JE v) = JF (S v)) (x : E) :
    c.kerMap S (JE x) = JE (c.kerMap S x) := by
  simp only [LocalDetChart.kerMap, add_apply, ContinuousLinearMap.id_apply,
    map_add, p1ord_ySol_J hc hS hSJ]

/-- **The frame `ω(S)` of `DET(T, P, ε)` has a constant sign against the complex orientation**:
there is one `t` with `p1orcDet (P S) = [t · ω(S)]` for every `S` in the ball commuting with the
complex structures (`t` compares chosen complex bases of `ker(P T)` and `F / R(P)` with the bases
`Module.finBasis` defining `ω`). -/
theorem p1ord_frame (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v)
    {c : LocalDetChart E F} (hc : P1ordJChart c JE JF) :
    ∃ t : ℝ, ∀ (S : E →L[ℝ] F) (hS : ‖S - c.T‖ < c.ε) (hSJ : ∀ v, S (JE v) = JF (S v)),
      haveI := c.finiteDimensional_ker S hS
      haveI := c.finiteDimensional_coker S hS
      ∃ h : t • c.frame S hS ≠ 0,
        p1ordDet hJE hJF (c.P ∘L S) (p1ord_comp_J hSJ hc.hP) =
          rayOfNeZero ℝ (t • c.frame S hS) h := by
  have hPTJ := p1ord_comp_J hc.hT hc.hP
  let JK := p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
    ((c.P ∘L c.T : E →L[ℝ] F) : E →ₗ[ℝ] F) hPTJ
  let JR := p1orcCokJ (JE := (JF : F →ₗ[ℝ] F)) (JF := (JF : F →ₗ[ℝ] F)) (c.P : F →ₗ[ℝ] F) hc.hP
  obtain ⟨n, a, ha⟩ := p1orc_exists_basis (p1orcKerJ_sq _ hPTJ (p1ord_sq hJE))
  obtain ⟨l, d, hd⟩ := p1orc_exists_basis (p1orcCokJ_sq _ hc.hP (p1ord_sq hJF))
  have h1 : finrank ℝ c.K = n * 2 := ha.card.symm
  have h2 : finrank ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F)) = l * 2 := hd.card.symm
  refine ⟨((Module.finBasis ℝ c.K).reindex (finCongr h1)).det (p1orcRe JK a) *
    (((Module.finBasis ℝ (F ⧸ LinearMap.range (c.P : F →ₗ[ℝ] F))).reindex
      (finCongr h2)).det (p1orcRe JR d))⁻¹, fun S hS hSJ => ?_⟩
  have := c.finiteDimensional_ker S hS
  have := c.finiteDimensional_coker S hS
  have hSPJ := p1ord_comp_J hSJ hc.hP
  let JS := p1orcKerJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
    ((c.P ∘L S : E →L[ℝ] F) : E →ₗ[ℝ] F) hSPJ
  let JCS := p1orcCokJ (JE := (JE : E →ₗ[ℝ] E)) (JF := (JF : F →ₗ[ℝ] F))
    ((c.P ∘L S : E →L[ℝ] F) : E →ₗ[ℝ] F) hSPJ
  have hK : ∀ v, c.kerEquiv S hS (JK v) = JS (c.kerEquiv S hS v) := fun v =>
    Subtype.ext (p1ord_kerMap_J hc hS hSJ v)
  have hCk : ∀ x, (cokerCompEquiv (c.isGoodLeftProj_of_lt S hS)).symm (JR x) =
      JCS ((cokerCompEquiv (c.isGoodLeftProj_of_lt S hS)).symm x) := by
    intro x
    induction x using Submodule.Quotient.induction_on with
    | H y => rfl
  have hA := p1orcBasis_map (c.kerEquiv S hS) hK ha
  have hD := p1orcBasis_map (cokerCompEquiv (c.isGoodLeftProj_of_lt S hS)).symm hCk hd
  have eA : p1orcRe JS (⇑(c.kerEquiv S hS) ∘ a) = ⇑(c.kerEquiv S hS) ∘ p1orcRe JK a :=
    (p1orcRe_map (J := JK) (J' := JS) (c.kerEquiv S hS).toLinearMap (fun v => hK v) a).symm
  have eD : p1orcRe JCS (⇑(cokerCompEquiv (c.isGoodLeftProj_of_lt S hS)).symm ∘ d) =
      ⇑(cokerCompEquiv (c.isGoodLeftProj_of_lt S hS)).symm ∘ p1orcRe JR d :=
    (p1orcRe_map (J := JR) (J' := JCS)
      (cokerCompEquiv (c.isGoodLeftProj_of_lt S hS)).symm.toLinearMap (fun v => hCk v) d).symm
  have key := c.linDetEquivOfEq_wedge_tmul S hS (T₀ := ((c.P ∘L S : E →L[ℝ] F) : E →ₗ[ℝ] F)) rfl
    (p1orcRe JS (⇑(c.kerEquiv S hS) ∘ a)) hA.2
    (p1orcRe JCS (⇑(cokerCompEquiv (c.isGoodLeftProj_of_lt S hS)).symm ∘ d)) hD.2 h1 h2
    (c.isGoodLeftProj_of_lt S hS).range_comp
  rw [linDetEquivOfEq_self, LinearEquiv.refl_apply] at key
  have k1 : (fun i => c.kerProj ((p1orcRe JS (⇑(c.kerEquiv S hS) ∘ a) i :
      LinearMap.ker ((c.P ∘L S : E →L[ℝ] F) : E →ₗ[ℝ] F)) : E)) = p1orcRe JK a := by
    rw [eA]
    funext i
    exact (c.lemma_6_5_2).2.2.2 S _
  have k2 : (fun i => Submodule.quotEquivOfEq _ _ (c.isGoodLeftProj_of_lt S hS).range_comp
      (p1orcRe JCS (⇑(cokerCompEquiv (c.isGoodLeftProj_of_lt S hS)).symm ∘ d) i)) =
      p1orcRe JR d := by
    rw [eD]
    funext i
    exact (cokerCompEquiv (c.isGoodLeftProj_of_lt S hS)).apply_symm_apply _
  rw [k1, k2] at key
  refine ⟨key ▸ tmul_ne_zero_of_ne_zero ((wedge_ne_zero_iff _).2 hA.1)
    (dualVec_ne_zero finrank_maxPow ((wedge_ne_zero_iff _).2 hD.1)), ?_⟩
  rw [p1ordDet_eq hJE hJF (c.P ∘L S) hSPJ hA hD, ray_eq_iff]
  exact (congrArg (fun z => SameRay ℝ z _) key).mpr SameRay.rfl

end Frame


/-! ## 6. The complex orientation is an orientation of `DET` -/

section Line

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {JE : E →L[ℝ] E} {JF : F →L[ℝ] F}

/-- **In the trivialization `γ_(T,P,ε)`, the complex orientation is the ray of the section
`S ↦ (γ^P_S)⁻¹(t · ω(S))`** (`coordInv S t`), which vanishes nowhere. -/
theorem p1ord_ray_coordInv (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v)
    {c : LocalDetChart E F} (hc : P1ordJChart c JE JF) {t : ℝ}
    (ht : ∀ (S : E →L[ℝ] F) (hS : ‖S - c.T‖ < c.ε) (hSJ : ∀ v, S (JE v) = JF (S v)),
      haveI := c.finiteDimensional_ker S hS
      haveI := c.finiteDimensional_coker S hS
      ∃ h : t • c.frame S hS ≠ 0,
        p1ordDet hJE hJF (c.P ∘L S) (p1ord_comp_J hSJ hc.hP) = rayOfNeZero ℝ (t • c.frame S hS) h)
    (S : FredholmOp E F) (hS : S ∈ c.baseSet) (hSJ : ∀ v, S.1 (JE v) = JF (S.1 v)) :
    haveI := S.2.finite_ker
    haveI : FiniteDimensional ℝ (F ⧸ LinearMap.range (S.1 : E →ₗ[ℝ] F)) := S.2.finite_coker
    ∃ h : c.coordInv S t ≠ 0, p1ordDet hJE hJF S.1 hSJ = rayOfNeZero ℝ (c.coordInv S t) h := by
  have := S.2.finite_ker
  have : FiniteDimensional ℝ (F ⧸ LinearMap.range (S.1 : E →ₗ[ℝ] F)) := S.2.finite_coker
  have hS' : ‖S.1 - c.T‖ < c.ε := hS
  obtain ⟨h0, hray⟩ := ht S.1 hS' hSJ
  have hg := p1ord_gamma hJE hJF S.2 (c.isGoodLeftProj_of_lt S.1 hS') hSJ hc.hP
  have hci := c.coordInv_apply hS' t
  have hne : c.coordInv S t ≠ 0 := by
    rw [hci]
    exact (LinearEquiv.map_ne_zero_iff _).2 h0
  refine ⟨hne, ?_⟩
  have key : p1ordDet hJE hJF S.1 hSJ = Module.Ray.map
      (gammaProj S.2 (c.isGoodLeftProj_of_lt S.1 hS')).symm
      (rayOfNeZero ℝ (t • c.frame S.1 hS') h0) := by
    refine ((Module.Ray.map (gammaProj S.2 (c.isGoodLeftProj_of_lt S.1 hS'))).symm_apply_apply
      _).symm.trans ?_
    refine (congrArg (Module.Ray.map (gammaProj S.2 (c.isGoodLeftProj_of_lt S.1 hS'))).symm
      (hg.trans hray)).trans ?_
    exact congrFun (congrArg DFunLike.coe
      (Module.Ray.map_symm (gammaProj S.2 (c.isGoodLeftProj_of_lt S.1 hS')))) _
  refine key.trans ((Module.Ray.map_apply _ _ _).trans ((ray_eq_iff _ _).2 ?_))
  exact (congrArg (fun z => SameRay ℝ _ z) hci).mpr SameRay.rfl

/-- **The complex orientation along a set `C` of Fredholm operators commuting with `J_E`, `J_F`**:
the ray `p1orcDet S` of each fibre of `DET` restricted to `C`. -/
def p1ordOri (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v) (C : Set (E →L[ℝ] F))
    (hC : ∀ T ∈ C, T.IsFredholm) (hCJ : ∀ T ∈ C, ∀ v, T (JE v) = JF (T v)) :
    ∀ S : C, Module.Ray ℝ (DetOn C hC S) := fun S =>
  haveI := (hC S.1 S.2).finite_ker
  haveI : FiniteDimensional ℝ (F ⧸ LinearMap.range (S.1 : E →ₗ[ℝ] F)) := (hC S.1 S.2).finite_coker
  p1ordDet hJE hJF S.1 (hCJ S.1 S.2)

/-- **The complex orientation is continuous in `DET(E, F)`**: along any set `C` of Fredholm
operators commuting with `J_E`, `J_F`, the rays `p1orcDet S` are given near every point by a
continuous nowhere-vanishing section of `DET` restricted to `C`. -/
theorem p1ord_isLineOrientation (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v)
    (C : Set (E →L[ℝ] F)) (hC : ∀ T ∈ C, T.IsFredholm)
    (hCJ : ∀ T ∈ C, ∀ v, T (JE v) = JF (T v)) :
    IsLineOrientation (DetOn C hC) (p1ordOri hJE hJF C hC hCJ) := by
  intro b₀
  obtain ⟨c, hcT, hc⟩ := p1ord_exists_jChart hJE hJF (hC b₀.1 b₀.2) (hCJ b₀.1 b₀.2)
  obtain ⟨t, ht⟩ := p1ord_frame hJE hJF hc
  obtain ⟨e, -, heB, heq⟩ := (proposition_6_5_8 (E := E) (F := F)).2 c
  have hU : {b : C | ‖b.1 - c.T‖ < c.ε} ∈ 𝓝 b₀ := by
    refine IsOpen.mem_nhds
      (isOpen_lt (continuous_subtype_val.sub continuous_const).norm continuous_const) ?_
    change ‖b₀.1 - c.T‖ < c.ε
    rw [hcT, sub_self, norm_zero]
    exact c.ε_pos
  have hsymm : ∀ S ∈ c.baseSet,
      (⟨S, c.coordInv S t⟩ : TotalSpace ℝ (DetFiber (E := E) (F := F))) =
      e.toOpenPartialHomeomorph.symm (S, t) := by
    intro S hS
    have hx : (⟨S, c.coordInv S t⟩ : TotalSpace ℝ (DetFiber (E := E) (F := F))) ∈
        e.source := e.mem_source.2 (heB ▸ hS)
    have he' : e ⟨S, c.coordInv S t⟩ = (S, t) := by
      rw [heq]
      exact Prod.ext rfl (c.coord_coordInv hS t)
    rw [← he', e.symm_apply_apply hx]
  have hcont : ContinuousOn (fun S : FredholmOp E F =>
      (⟨S, c.coordInv S t⟩ : TotalSpace ℝ (DetFiber (E := E) (F := F)))) c.baseSet := by
    refine ContinuousOn.congr (e.toOpenPartialHomeomorph.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn ?_) hsymm
    intro S hS
    exact e.mem_target.2 (heB ▸ hS)
  refine ⟨_, hU, fun b => c.coordInv (fredholmIncl hC b) t, ?_, fun b hb =>
    p1ord_ray_coordInv hJE hJF hc ht (fredholmIncl hC b) hb (hCJ b.1 b.2)⟩
  rw [(inducing_pullbackTotalSpaceEmbedding ℝ (DetFiber (E := E) (F := F))
    (fredholmIncl hC)).continuousOn_iff]
  exact continuousOn_id.prodMk (hcont.comp (map_continuous _).continuousOn fun b hb => hb)

/-- **The complex orientation as an orientation of the line bundle `DET` over `C`.** -/
def p1ordLineOri (hJE : ∀ v, JE (JE v) = -v) (hJF : ∀ v, JF (JF v) = -v)
    (C : Set (E →L[ℝ] F)) (hC : ∀ T ∈ C, T.IsFredholm)
    (hCJ : ∀ T ∈ C, ∀ v, T (JE v) = JF (T v)) : LineOrientation (DetOn C hC) :=
  ⟨p1ordOri hJE hJF C hC hCJ, p1ord_isLineOrientation hJE hJF C hC hCJ⟩

end Line

/-- **The hypotheses can be met**: `E = F = ℂ` with `J = i` and `C = {id}`. -/
theorem p1ord_ori_example :
    ∃ (J : ℂ →L[ℝ] ℂ) (C : Set (ℂ →L[ℝ] ℂ)) (hJ : ∀ v, J (J v) = -v)
      (hC : ∀ T ∈ C, T.IsFredholm) (hCJ : ∀ T ∈ C, ∀ v, T (J v) = J (T v)),
      C.Nonempty ∧ IsLineOrientation (DetOn C hC) (p1ordOri hJ hJ C hC hCJ) := by
  have hJ : ∀ v : ℂ, (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ)
      ((Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) v) = -v := fun v => by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hC : ∀ T ∈ ({ContinuousLinearMap.id ℝ ℂ} : Set (ℂ →L[ℝ] ℂ)), T.IsFredholm := by
    rintro T rfl
    exact isFredholm_of_banach _ inferInstance (Submodule.closed_of_finiteDimensional _)
      Submodule.CoFG.of_finite
  have hCJ : ∀ T ∈ ({ContinuousLinearMap.id ℝ ℂ} : Set (ℂ →L[ℝ] ℂ)), ∀ v,
      T ((Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) v) =
        (Complex.I • ContinuousLinearMap.id ℝ ℂ : ℂ →L[ℝ] ℂ) (T v) := by
    rintro T rfl v
    rfl
  exact ⟨_, _, hJ, hC, hCJ, ⟨_, rfl⟩, p1ord_isLineOrientation hJ hJ _ hC hCJ⟩

end GWMemoir

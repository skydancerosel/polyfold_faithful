import GWMemoir.P1Kw19
import GWMemoir.P1Ks2
import GWMemoir.S2MobPull

/-!
# The data of the memoir's bundle charts for a compatible `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and formula
(3.9), for the target `(S², J)`.  The data of the bundle charts are an exponential map (local
addition) `L` and maps `Γ` of the tangent spaces which are complex linear **for `J`**.  Let
`ψ : (S², jStd) → (S², J)` be biholomorphic.

* `P1jcUnif.pullL`: the local addition `(q, v) ↦ ψ⁻¹(L(ψ q, dψ v))`;
* `P1kwTrJ`, `P1kwTrJ.pull`: the maps `Γ(q, v) : T_q → T_{L(q, v)}`, complex linear for `J`, and
  `dψ⁻¹ ∘ Γ(ψ q, dψ v) ∘ dψ`, which is complex linear for `jStd`;
* `P1kwGJ`, `P1kwGJ.pull`: the same for the maps `Γ(p, q) : T_p → T_q` near the diagonal;
* `P1kwG.toJ`, `P1kwGJ.tr`: such maps exist for every `J` with a biholomorphic `ψ`, and along every
  local addition.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric

noncomputable section

namespace GWMemoir

local notation "𝐈" => 𝓘(ℝ, E2)

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J)

/-! ## 1. The derivative of `ψ` -/

/-- The derivative of a diffeomorphism of `S²`, read in `ℝ³`, is smooth. -/
lemma p1kw_hatD_smooth (g : Diffeomorph 𝐈 𝐈 S2 S2 ∞) :
    ContMDiff 𝐈 𝓘(ℝ, E3 →L[ℝ] E3) ∞ fun q => p1wiHat q (g q) (p1jcD g q) := fun q =>
  p1kj_dfam (F := fun _ => g) (c := id) (D := univ) isOpen_univ
    (fun p _ => (g.contMDiff.comp contMDiff_snd) p) contMDiff_id (mem_univ _)

/-- `ψ⁻¹ : (S², J) → (S², jStd)` is holomorphic. -/
lemma P1jcUnif.symm_J (q : S2) (v : E2) :
    p1jcD U.ψ.symm q (J.J q v) = jStdMap (U.ψ.symm q) (p1jcD U.ψ.symm q v) := U.hol_symm.holo q v

lemma P1jcUnif.symm_comp (q : S2) :
    (p1jcD U.ψ.symm (U.ψ q)).comp (p1jcD U.ψ q) = ContinuousLinearMap.id ℝ E2 :=
  ContinuousLinearMap.ext fun v => U.D_symm q v

/-! ## 2. The local addition -/

/-- **The local addition `(q, v) ↦ ψ⁻¹(L(ψ q, dψ v))`.** -/
def P1jcUnif.pullL (L : LocalAddition E2 S2) : LocalAddition E2 S2 where
  O := tangentMap 𝐈 𝐈 U.ψ ⁻¹' L.O
  isOpen := L.isOpen.preimage (U.smooth.contMDiff_tangentMap (m := ∞) (by simp)).continuous
  zero_mem q := by
    change (⟨U.ψ q, p1jcD U.ψ q 0⟩ : TangentBundle 𝐈 S2) ∈ L.O
    rw [map_zero]
    exact L.zero_mem _
  convex q := (L.convex (U.ψ q)).linear_preimage (p1jcD U.ψ q : E2 →ₗ[ℝ] E2)
  ex p := U.ψ.symm (L.ex ⟨U.ψ p.1, p1jcD U.ψ p.1 p.2⟩)
  smooth := U.smooth_symm.comp_contMDiffOn (L.smooth.comp
    (U.smooth.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffOn (fun _ h => h))
  ex_zero q := by
    change U.ψ.symm (L.ex ⟨U.ψ q, p1jcD U.ψ q 0⟩) = q
    rw [map_zero]
    exact (congrArg U.ψ.symm (L.ex_zero (U.ψ q))).trans (U.ψ.symm_apply_apply q)
  deriv_zero q := by
    have e : (fun v : E2 => U.ψ.symm (L.ex ⟨U.ψ q, p1jcD U.ψ q v⟩)) =
        U.ψ.symm ∘ ((fun w : E2 => L.ex ⟨U.ψ q, w⟩) ∘ p1jcD U.ψ q) := rfl
    have hL : MDifferentiableAt 𝐈 𝐈 (fun w : E2 => L.ex ⟨U.ψ q, w⟩) (p1jcD U.ψ q 0) := by
      by_contra h
      have h1 := L.deriv_zero (U.ψ q)
      rw [map_zero] at h
      rw [mfderiv_zero_of_not_mdifferentiableAt h] at h1
      obtain ⟨v, hv⟩ := exists_ne (0 : E2)
      exact hv (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).symm
    have hD : MDifferentiableAt 𝐈 𝐈 (p1jcD U.ψ q) (0 : E2) :=
      (p1jcD U.ψ q).differentiableAt.mdifferentiableAt
    have h1 := mfderiv_comp (0 : E2) ((U.smooth_symm _).mdifferentiableAt (by simp))
      (hL.comp (0 : E2) hD)
    have h2 := mfderiv_comp (0 : E2) hL hD
    have h3 : mfderiv 𝐈 𝐈 (p1jcD U.ψ q) (0 : E2) = p1jcD U.ψ q := by
      rw [mfderiv_eq_fderiv]; exact (p1jcD U.ψ q).fderiv
    refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg (fun T : E2 →L[ℝ] E2 => T v) h1).trans ?_
    refine (congrArg (fun T : E2 →L[ℝ] E2 => p1jcD U.ψ.symm (L.ex ⟨U.ψ q, p1jcD U.ψ q 0⟩) (T v))
      h2).trans ?_
    change p1jcD U.ψ.symm (L.ex ⟨U.ψ q, p1jcD U.ψ q 0⟩)
      ((mfderiv 𝐈 𝐈 (fun w : E2 => L.ex ⟨U.ψ q, w⟩) (p1jcD U.ψ q 0) : E2 →L[ℝ] E2)
        ((mfderiv 𝐈 𝐈 (p1jcD U.ψ q) (0 : E2) : E2 →L[ℝ] E2) v)) = v
    rw [h3, map_zero, L.deriv_zero, show L.ex ⟨U.ψ q, (0 : E2)⟩ = U.ψ q from L.ex_zero _]
    exact U.D_symm q v
  embedding q := by
    let S := {v : TangentSpace 𝐈 q // (⟨q, v⟩ : TangentBundle 𝐈 S2) ∈ tangentMap 𝐈 𝐈 U.ψ ⁻¹' L.O}
    let S' := {w : TangentSpace 𝐈 (U.ψ q) // (⟨U.ψ q, w⟩ : TangentBundle 𝐈 S2) ∈ L.O}
    have hr : ∀ w : E2, p1jcD U.ψ q (p1jcD U.ψ.symm (U.ψ q) w) = w := fun w => by
      have h := U.D_symm' (U.ψ q) w
      rwa [U.ψ.symm_apply_apply] at h
    let g : S → S' := fun v => ⟨p1jcD U.ψ q v.1, v.2⟩
    let h : S' → S := fun w => ⟨p1jcD U.ψ.symm (U.ψ q) w.1, by
      change (⟨U.ψ q, p1jcD U.ψ q (p1jcD U.ψ.symm (U.ψ q) w.1)⟩ : TangentBundle 𝐈 S2) ∈ L.O
      exact (congrArg (fun z : E2 => (⟨U.ψ q, z⟩ : TangentBundle 𝐈 S2) ∈ L.O) (hr w.1)).mpr w.2⟩
    have hh : Continuous h :=
      ((p1jcD U.ψ.symm (U.ψ q)).continuous.comp continuous_subtype_val).subtype_mk _
    have hg' : Continuous g := ((p1jcD U.ψ q).continuous.comp continuous_subtype_val).subtype_mk _
    have hg : Topology.IsEmbedding g :=
      (show LeftInverse h g from fun v => Subtype.ext (U.D_symm q v.1)).isEmbedding hh hg'
    exact U.ψ.symm.toHomeomorph.isEmbedding.comp ((L.embedding (U.ψ q)).comp hg)

/-- `ψ(L'(q, v)) = L(ψ q, dψ v)`. -/
lemma P1jcUnif.pullL_ex (L : LocalAddition E2 S2) (q : S2) (v : E2) :
    U.ψ ((U.pullL L).ex ⟨q, v⟩) = L.ex ⟨U.ψ q, p1jcD U.ψ q v⟩ := U.ψ.apply_symm_apply _

/-! ## 3. The maps `Γ` -/

/-- The conjugate `dψ⁻¹ ∘ T ∘ dψ` of a map `T : T_{ψ p} → T_q`. -/
def P1jcUnif.cj (p q : S2) (T : E2 →L[ℝ] E2) : E2 →L[ℝ] E2 :=
  (p1jcD U.ψ.symm q).comp (T.comp (p1jcD U.ψ p))

lemma P1jcUnif.D_cj (p q : S2) (T : E2 →L[ℝ] E2) (v : E2) :
    p1jcD U.ψ (U.ψ.symm q) (U.cj p q T v) = T (p1jcD U.ψ p v) := U.D_symm' q _

lemma P1jcUnif.cj_J {p q : S2} {T : E2 →L[ℝ] E2}
    (h : T.comp (J.J (U.ψ p)) = (J.J q).comp T) :
    (U.cj p q T).comp (jStdMap p) = (jStdMap (U.ψ.symm q)).comp (U.cj p q T) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 : T (J.J (U.ψ p) (p1jcD U.ψ p v)) = J.J q (T (p1jcD U.ψ p v)) :=
    congrArg (fun T : E2 →L[ℝ] E2 => T (p1jcD U.ψ p v)) h
  change p1jcD U.ψ.symm q (T (p1jcD U.ψ p (jStdMap p v))) =
    jStdMap (U.ψ.symm q) (p1jcD U.ψ.symm q (T (p1jcD U.ψ p v)))
  rw [U.holo, h1, U.symm_J]

lemma P1jcUnif.cj_hat (p q : S2) (T : E2 →L[ℝ] E2) :
    p1wiHat p (U.ψ.symm q) (U.cj p q T) = (p1wiHat q (U.ψ.symm q) (p1jcD U.ψ.symm q)).comp
      ((p1wiHat (U.ψ p) q T).comp (p1wiHat p (U.ψ p) (p1jcD U.ψ p))) := by
  rw [P1jcUnif.cj, p1wiHat_comp p q, p1wiHat_comp p (U.ψ p)]

/-- **A smooth trivialisation along a local addition, complex linear for `J`.** -/
structure P1kwTrJ (J : AlmostComplexStructure E2 S2) (L : LocalAddition E2 S2) where
  Γ : S2 → E2 → E2 →L[ℝ] E2
  O : Set (TangentBundle 𝐈 S2)
  isOpen : IsOpen O
  zero_mem : ∀ q : S2, (⟨q, 0⟩ : TangentBundle 𝐈 S2) ∈ O
  smooth : ContMDiffOn 𝐈.tangent 𝓘(ℝ, E3 →L[ℝ] E3) ∞
    (fun v : TangentBundle 𝐈 S2 => p1wiHat v.1 (L.ex v) (Γ v.1 v.2)) O
  comp_J : ∀ (q : S2) (v : E2), (⟨q, v⟩ : TangentBundle 𝐈 S2) ∈ O →
    (Γ q v).comp (J.J q) = (J.J (L.ex ⟨q, v⟩)).comp (Γ q v)
  zero : ∀ q : S2, Γ q 0 = ContinuousLinearMap.id ℝ E2

/-- **The trivialisation `dψ⁻¹ ∘ Γ(ψ q, dψ v) ∘ dψ`** along the local addition `U.pullL L`. -/
def P1kwTrJ.pull {L : LocalAddition E2 S2} (T : P1kwTrJ J L) : P1kwTr (U.pullL L) where
  Γ q v := U.cj q (L.ex ⟨U.ψ q, p1jcD U.ψ q v⟩) (T.Γ (U.ψ q) (p1jcD U.ψ q v))
  O := tangentMap 𝐈 𝐈 U.ψ ⁻¹' (T.O ∩ L.O)
  isOpen := (T.isOpen.inter L.isOpen).preimage
    (U.smooth.contMDiff_tangentMap (m := ∞) (by simp)).continuous
  zero_mem q := by
    change (⟨U.ψ q, p1jcD U.ψ q 0⟩ : TangentBundle 𝐈 S2) ∈ T.O ∩ L.O
    rw [map_zero]
    exact ⟨T.zero_mem _, L.zero_mem _⟩
  smooth := by
    have ht := (U.smooth.contMDiff_tangentMap (m := ∞) (by simp)).contMDiffOn
      (s := tangentMap 𝐈 𝐈 U.ψ ⁻¹' (T.O ∩ L.O))
    have h1 := (T.smooth.mono inter_subset_left).comp ht fun _ h => h
    have h2 := (p1kw_hatD_smooth U.ψ.symm).comp_contMDiffOn
      ((L.smooth.mono inter_subset_right).comp ht fun _ h => h)
    have h3 := ((p1kw_hatD_smooth U.ψ).comp
      (Bundle.contMDiff_proj (n := ∞) (IB := 𝐈) (TangentSpace 𝐈 : S2 → Type))).contMDiffOn
      (s := tangentMap 𝐈 𝐈 U.ψ ⁻¹' (T.O ∩ L.O))
    exact (h2.clm_comp (h1.clm_comp h3)).congr fun v _ => U.cj_hat _ _ _
  comp_J q v h := U.cj_J (T.comp_J _ _ h.1)
  zero q := by
    refine ContinuousLinearMap.ext fun v => ?_
    change p1jcD U.ψ.symm (L.ex ⟨U.ψ q, p1jcD U.ψ q 0⟩)
      (T.Γ (U.ψ q) (p1jcD U.ψ q 0) (p1jcD U.ψ q v)) = v
    rw [map_zero, T.zero, show L.ex ⟨U.ψ q, (0 : E2)⟩ = U.ψ q from L.ex_zero _]
    exact U.D_symm q v

/-- **A smooth trivialisation of `TS²` near the diagonal, complex linear for `J`.** -/
structure P1kwGJ (J : AlmostComplexStructure E2 S2) where
  G : S2 → S2 → E2 →L[ℝ] E2
  V : Set (S2 × S2)
  isOpen : IsOpen V
  smooth : ContMDiffOn (𝐈.prod 𝐈) 𝓘(ℝ, E3 →L[ℝ] E3) ∞ (fun r => p1wiHat r.1 r.2 (G r.1 r.2)) V
  comp_J : ∀ p q, (p, q) ∈ V → (G p q).comp (J.J p) = (J.J q).comp (G p q)
  diag : ∀ p : S2, (p, p) ∈ V
  one : ∀ p : S2, G p p = ContinuousLinearMap.id ℝ E2

/-- **The trivialisation `dψ⁻¹ ∘ Γ(ψ p, ψ q) ∘ dψ`.** -/
def P1kwGJ.pull (X : P1kwGJ J) : P1kwG where
  G p q := U.cj p (U.ψ q) (X.G (U.ψ p) (U.ψ q))
  V := Prod.map U.ψ U.ψ ⁻¹' X.V
  isOpen := X.isOpen.preimage (U.smooth.continuous.prodMap U.smooth.continuous)
  smooth := by
    have hm := (U.smooth.prodMap U.smooth).contMDiffOn (s := Prod.map U.ψ U.ψ ⁻¹' X.V)
    have h1 := X.smooth.comp hm fun _ h => h
    have h2 := (((p1kw_hatD_smooth U.ψ.symm).comp U.smooth).comp
      (contMDiff_snd (I := 𝐈) (J := 𝐈) (M := S2) (N := S2))).contMDiffOn
      (s := Prod.map U.ψ U.ψ ⁻¹' X.V)
    have h3 := ((p1kw_hatD_smooth U.ψ).comp
      (contMDiff_fst (I := 𝐈) (J := 𝐈) (M := S2) (N := S2))).contMDiffOn
      (s := Prod.map U.ψ U.ψ ⁻¹' X.V)
    refine (h2.clm_comp (h1.clm_comp h3)).congr fun r _ => ?_
    have h := U.cj_hat r.1 (U.ψ r.2) (X.G (U.ψ r.1) (U.ψ r.2))
    refine Eq.trans ?_ h
    change p1wiHat r.1 r.2 _ = p1wiHat r.1 (U.ψ.symm (U.ψ r.2)) _
    rw [U.ψ.symm_apply_apply]
  comp_J p q h := by
    have h1 := U.cj_J (X.comp_J _ _ h)
    rwa [U.ψ.symm_apply_apply] at h1
  diag p := X.diag _
  one p := by
    refine ContinuousLinearMap.ext fun v => ?_
    change p1jcD U.ψ.symm (U.ψ p) (X.G (U.ψ p) (U.ψ p) (p1jcD U.ψ p v)) = v
    rw [X.one]
    exact U.D_symm p v

/-- `dψ ∘ Γ'(p, q) = Γ(ψ p, ψ q) ∘ dψ`. -/
lemma P1kwGJ.D_pull (X : P1kwGJ J) (p q : S2) (v : E2) :
    p1jcD U.ψ q ((X.pull U).G p q v) = X.G (U.ψ p) (U.ψ q) (p1jcD U.ψ p v) := by
  have h := U.D_cj p (U.ψ q) (X.G (U.ψ p) (U.ψ q)) v
  rwa [U.ψ.symm_apply_apply] at h

/-! ## 4. Existence -/

/-- **The trivialisation `dψ ∘ Γ(ψ⁻¹ p, ψ⁻¹ q) ∘ dψ⁻¹`**, complex linear for `J`. -/
def P1kwG.toJ (X : P1kwG) : P1kwGJ J where
  G p q := (p1jcD U.ψ (U.ψ.symm q)).comp ((X.G (U.ψ.symm p) (U.ψ.symm q)).comp (p1jcD U.ψ.symm p))
  V := Prod.map U.ψ.symm U.ψ.symm ⁻¹' X.V
  isOpen := X.isOpen.preimage (U.smooth_symm.continuous.prodMap U.smooth_symm.continuous)
  smooth := by
    have hm := (U.smooth_symm.prodMap U.smooth_symm).contMDiffOn
      (s := Prod.map U.ψ.symm U.ψ.symm ⁻¹' X.V)
    have h1 := X.smooth.comp hm fun _ h => h
    have h2 := (((p1kw_hatD_smooth U.ψ).comp U.smooth_symm).comp
      (contMDiff_snd (I := 𝐈) (J := 𝐈) (M := S2) (N := S2))).contMDiffOn
      (s := Prod.map U.ψ.symm U.ψ.symm ⁻¹' X.V)
    have h3 := ((p1kw_hatD_smooth U.ψ.symm).comp
      (contMDiff_fst (I := 𝐈) (J := 𝐈) (M := S2) (N := S2))).contMDiffOn
      (s := Prod.map U.ψ.symm U.ψ.symm ⁻¹' X.V)
    refine (h2.clm_comp (h1.clm_comp h3)).congr fun r _ => ?_
    have e : p1wiHat r.1 (U.ψ (U.ψ.symm r.2)) ((p1jcD U.ψ (U.ψ.symm r.2)).comp
        ((X.G (U.ψ.symm r.1) (U.ψ.symm r.2)).comp (p1jcD U.ψ.symm r.1))) =
        (p1wiHat (U.ψ.symm r.2) (U.ψ (U.ψ.symm r.2)) (p1jcD U.ψ (U.ψ.symm r.2))).comp
          ((p1wiHat (U.ψ.symm r.1) (U.ψ.symm r.2) (X.G (U.ψ.symm r.1) (U.ψ.symm r.2))).comp
            (p1wiHat r.1 (U.ψ.symm r.1) (p1jcD U.ψ.symm r.1))) := by
      rw [p1wiHat_comp r.1 (U.ψ.symm r.2), p1wiHat_comp r.1 (U.ψ.symm r.1)]
    refine Eq.trans ?_ e
    change p1wiHat r.1 r.2 _ = _
    rw [U.ψ.apply_symm_apply]
  comp_J p q h := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 : X.G (U.ψ.symm p) (U.ψ.symm q) (jStdMap (U.ψ.symm p) (p1jcD U.ψ.symm p v)) =
        jStdMap (U.ψ.symm q) (X.G (U.ψ.symm p) (U.ψ.symm q) (p1jcD U.ψ.symm p v)) :=
      congrArg (fun T : E2 →L[ℝ] E2 => T (p1jcD U.ψ.symm p v)) (X.comp_J _ _ h)
    change p1jcD U.ψ (U.ψ.symm q) (X.G (U.ψ.symm p) (U.ψ.symm q) (p1jcD U.ψ.symm p (J.J p v))) =
      J.J q (p1jcD U.ψ (U.ψ.symm q) (X.G (U.ψ.symm p) (U.ψ.symm q) (p1jcD U.ψ.symm p v)))
    rw [U.symm_J, h1, U.holo, U.ψ.apply_symm_apply]
  diag p := X.diag _
  one p := by
    refine ContinuousLinearMap.ext fun v => ?_
    change p1jcD U.ψ (U.ψ.symm p) (X.G (U.ψ.symm p) (U.ψ.symm p) (p1jcD U.ψ.symm p v)) = v
    rw [X.one]
    exact U.D_symm' p v

/-- **The trivialisation `Γ(q, L(q, v))` along a local addition.** -/
def P1kwGJ.tr (X : P1kwGJ J) (L : LocalAddition E2 S2) : P1kwTrJ J L where
  Γ q v := X.G q (L.ex ⟨q, v⟩)
  O := {v | v ∈ L.O ∧ (v.1, L.ex v) ∈ X.V}
  isOpen := ((FiberBundle.continuous_proj E2 (TangentSpace 𝐈 : S2 → Type)).continuousOn.prodMk
    L.smooth.continuousOn).isOpen_inter_preimage L.isOpen X.isOpen
  zero_mem q := ⟨L.zero_mem q, by
    change (q, L.ex ⟨q, (0 : E2)⟩) ∈ X.V
    rw [show L.ex ⟨q, (0 : E2)⟩ = q from L.ex_zero q]; exact X.diag q⟩
  smooth := X.smooth.comp (((Bundle.contMDiff_proj (n := ∞) (IB := 𝐈)
    (TangentSpace 𝐈 : S2 → Type)).contMDiffOn.prodMk L.smooth).mono fun _ h => h.1) fun _ h => h.2
  comp_J q v h := X.comp_J _ _ h.2
  zero q := by
    rw [show L.ex ⟨q, (0 : E2)⟩ = q from L.ex_zero q]; exact X.one q

end GWMemoir

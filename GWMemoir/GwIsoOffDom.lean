import GWMemoir.GwIsoFullTorus

/-!
# The torus `S_{a₀}` with its shape as deformation parameter

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 2.12 (good
uniformizing families of noded Riemann surfaces), Definition 3.6 (1), (10) and Definition 3.9
(p. 67), at a glued torus `S_{a₀}`, `0 < |a₀| < 1/2`, of the self-node of `sphereNode`
(`GWMemoir.GwIsoTorusSurf`).

`S_{a₀}` has no nodal pairs and one marked point `e₀`; with it, the torus is stable
(`gwIsoT_surf_not_unstable`, `gwIsoF_card_aut`), so the empty set is a stabilization
(Definition 3.1) and the family of Definition 3.6 (1) has no gluing parameter: it is a
deformation `b ↦ j(b)` of the complex structure of the surface `S_{a₀}`, with one complex
parameter (the dimension of the moduli of a torus with one marked point).  We take the shape
of the torus as this parameter.  Through `Φ_{a₀} : S_{a₀} → T_{a₀} = ℂ / (iℤ + τ₀ℤ)`,
`τ₀ = L₀ + iϑ₀ = R(a₀) + 2 + iϑ(a₀)`:

* `gwIsoO_P a₀ b`: the parameters `L₀ + Re b`, `ϑ₀ + Im b`, i.e. the torus
  `T_b = ℂ / (iℤ + (τ₀ + b)ℤ)`; `gwIsoO_P_zero`: `T_0 = T_{a₀}`.
* `gwIsoO_surf P`: the set `S_{a₀}`, with the topology of `S_{a₀}` (`gwIsoO_surf_top`), the
  charts and the complex structure of `T_P` read through `Φ_{a₀}`, the marked point `e₀` and no
  nodal pairs; `gwIsoO_dom b = gwIsoO_surf (gwIsoO_P a₀ b)` is `(S_{a₀}, j(b), e₀)`, and
  `gwIsoO_dom_zero`: `j(0)` is the complex structure of `S_{a₀}`.  The charts of `T_P` and
  `T_{P'}` differ by the real-linear map `gwIsoO_C P P'` (`gwIsoO_pi_C`).
* `gwIsoO_Rn P`: `R_{a₀}` (`ζ ↦ -ζ` on the torus) is an automorphism of every `gwIsoO_surf P`,
  so `ℤ/2` acts on every member of the family and trivially on `b`
  (`gwIsoO_dIso`, Definition 3.6 (10) with `g ∗ b = b`).
* **`gwIsoO_T_classify`**: an isomorphism `gwIsoO_surf_{a} P → gwIsoO_surf_{a'} P'` of noded
  Riemann surfaces (`L' > 1`) forces `L = L'`, `ϑ ≡ ϑ' mod ℤ`, and reads `ζ ↦ ±ζ` on the tori.
* **`gwIsoO_dom_eq`**: for `|b|, |b'| < 1/4`, `(S_{a₀}, j(b)) ≅ (S_{a₀}, j(b'))` forces `b = b'`;
  **`gwIsoO_aut_cases`**: the automorphisms of `(S_{a₀}, j(b), e₀)` are `1` and `R_{a₀}`.
* **`gwIsoO_shape_of_iso`**: `S_a ≅ (S_{a₀}, j(b))` forces `τ(a) ≡ τ₀ + b mod iℤ`, i.e.
  `R(a) = R(a₀) + Re b` and `ϑ(a) ≡ ϑ(a₀) + Im b mod ℤ`; conversely
  **`gwIsoO_isoShape`**: for `b = τ(a) - τ₀` there is an isomorphism `S_a ≅ (S_{a₀}, j(b))`,
  the identity on the torus `T_{τ(a)}`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The shape parameter -/

lemma gwIsoO_TP_ext {P Q : GwIsoTP} (hL : P.L = Q.L) (hϑ : P.ϑ = Q.ϑ) : P = Q := by
  obtain ⟨L, ϑ, h⟩ := P
  obtain ⟨L', ϑ', h'⟩ := Q
  simp only at hL hϑ
  subst hL hϑ
  rfl

/-- **The deformed torus parameters** `L = L₀ + Re b`, `ϑ = ϑ₀ + Im b`, where `(L₀, ϑ₀)` are
those of `S_a`: the torus `ℂ / (iℤ + (τ₀ + b)ℤ)`, `τ₀ = L₀ + iϑ₀`. -/
def gwIsoO_P (a b : ℂ) : GwIsoTP :=
  ⟨max ((gwIsoT_P a).L + b.re) 1, (gwIsoT_P a).ϑ + b.im, le_max_right _ _⟩

/-- **`b = 0` is the torus of `S_a`.** -/
lemma gwIsoO_P_zero (a : ℂ) : gwIsoO_P a 0 = gwIsoT_P a := by
  refine gwIsoO_TP_ext ?_ ?_
  · change max ((gwIsoT_P a).L + (0 : ℂ).re) 1 = (gwIsoT_P a).L
    rw [Complex.zero_re, add_zero]
    exact max_eq_left (gwIsoT_P a).one_le
  · change (gwIsoT_P a).ϑ + (0 : ℂ).im = (gwIsoT_P a).ϑ
    rw [Complex.zero_im, add_zero]

lemma gwIsoO_P_ϑ (a b : ℂ) : (gwIsoO_P a b).ϑ = glTwist a + b.im := rfl

section Shape

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

include ha0 ha in
lemma gwIsoO_P_L {b : ℂ} (hb : ‖b‖ < 1 / 4) : (gwIsoO_P a b).L = glLength a + 2 + b.re := by
  have h4 := four_lt_glLength ha0 ha
  have hre := (abs_le.1 (Complex.abs_re_le_norm b)).1
  change max ((gwIsoT_P a).L + b.re) 1 = _
  rw [gwIsoT_P_L ha0 ha]
  exact max_eq_left (by linarith)

include ha0 ha in
lemma gwIsoO_one_lt_L {b : ℂ} (hb : ‖b‖ < 1 / 4) : 1 < (gwIsoO_P a b).L := by
  have h4 := four_lt_glLength ha0 ha
  have hre := (abs_le.1 (Complex.abs_re_le_norm b)).1
  rw [gwIsoO_P_L ha0 ha hb]
  linarith

end Shape

/-! ## 2. The real-linear change of coordinates between two tori -/

/-- The real-linear map `ζ ↦ ζ + Re ζ ((L' - L) + i(ϑ' - ϑ)) / L`, which maps `L + iϑ` to
`L' + iϑ'` and keeps `i`. -/
def gwIsoO_C (P P' : GwIsoTP) (ζ : ℂ) : ℂ :=
  ζ + (ζ.re : ℂ) * ⟨(P'.L - P.L) / P.L, (P'.ϑ - P.ϑ) / P.L⟩

lemma gwIsoO_C_re (P P' : GwIsoTP) (ζ : ℂ) : (gwIsoO_C P P' ζ).re = ζ.re * P'.L / P.L := by
  have := gwIsoT_L_ne P
  simp only [gwIsoO_C, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  field_simp
  ring

lemma gwIsoO_C_im (P P' : GwIsoTP) (ζ : ℂ) :
    (gwIsoO_C P P' ζ).im = ζ.im + ζ.re * (P'.ϑ - P.ϑ) / P.L := by
  simp only [gwIsoO_C, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero]
  ring

/-- **`π_P = π_{P'} ∘ C`**: the identity of `S¹ × S¹` reads `C` on the lifts. -/
lemma gwIsoO_pi_C (P P' : GwIsoTP) (ζ : ℂ) :
    gwIsoT_pi P' (gwIsoO_C P P' ζ) = gwIsoT_pi P ζ := by
  have h := gwIsoT_L_ne P
  have h' := gwIsoT_L_ne P'
  rw [gwIsoT_pi_apply, gwIsoT_pi_apply, gwIsoO_C_re, gwIsoO_C_im]
  congr 1
  · field_simp
  · field_simp
    ring

lemma gwIsoO_C_C (P P' : GwIsoTP) (ζ : ℂ) : gwIsoO_C P' P (gwIsoO_C P P' ζ) = ζ := by
  have h := gwIsoT_L_ne P
  have h' := gwIsoT_L_ne P'
  apply Complex.ext
  · rw [gwIsoO_C_re, gwIsoO_C_re]
    field_simp
  · rw [gwIsoO_C_im, gwIsoO_C_im, gwIsoO_C_re]
    field_simp
    ring

lemma gwIsoO_contDiff_C (P P' : GwIsoTP) : ContDiff ℝ ∞ (gwIsoO_C P P') := by
  unfold gwIsoO_C
  have h1 : ContDiff ℝ ∞ fun ζ : ℂ => ((ζ.re : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  exact contDiff_id.add (h1.mul contDiff_const)

/-! ## 3. `S_a` with the complex structure of the torus `T_P` -/

section Surf

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- `Φ_a`, read as a bijection onto the torus with parameters `P` (the same set `S¹ × S¹`). -/
def gwIsoO_e (P : GwIsoTP) : gwIsoT_Sa a ≃ GwIsoTor P := gwIsoT_e ha0 ha

/-- **`S_a` with the complex structure of `T_P`**: the set `S_a`, its topology, the charts of
`T_P` read through `Φ_a` (so the complex structure is multiplication by `i` in these charts),
the marked point `e₀` and no nodal pairs. -/
def gwIsoO_surf (P : GwIsoTP) : NodalSurface 1 where
  S := GwIsoTT (gwIsoO_e ha0 ha P)
  j := gwIsoTT_j _
  marked := ⟨fun _ => gwIsoT_mark a, fun _ _ _ => Subsingleton.elim _ _⟩
  nodes := ∅
  finite_nodes := finite_empty
  not_diag := by simp
  disjoint := by simp
  marked_not_nodal := by simp
  connected := connectedSpace_quot _

/-- For the parameters of `S_a` it is `S_a`. -/
lemma gwIsoO_surf_self : gwIsoO_surf ha0 ha (gwIsoT_P a) = gwIsoT_surf ha0 ha := rfl

/-- **The topology does not depend on `P`**: it is that of `S_a`. -/
lemma gwIsoO_surf_top (P : GwIsoTP) :
    @Eq (TopologicalSpace (gwIsoT_Sa a)) (gwIsoO_surf ha0 ha P).top (gwIsoT_surf ha0 ha).top :=
  rfl

/-- **The domain family** `b ↦ (S_a, j(b), e₀)`, `j(b)` the complex structure of
`T_b = ℂ / (iℤ + (τ₀ + b)ℤ)` read through `Φ_a`. -/
abbrev gwIsoO_dom (b : ℂ) : NodalSurface 1 := gwIsoO_surf ha0 ha (gwIsoO_P a b)

/-- **`j(0)` is the complex structure of `S_a`.** -/
lemma gwIsoO_dom_zero : gwIsoO_dom ha0 ha 0 = gwIsoT_surf ha0 ha := by
  unfold gwIsoO_dom
  rw [gwIsoO_P_zero]
  exact gwIsoO_surf_self ha0 ha

/-- **The component is stable**: `S_a` is not simply connected and carries `e₀`. -/
theorem gwIsoO_surf_not_unstable (P : GwIsoTP) (x : (gwIsoO_surf ha0 ha P).S) :
    ¬ (gwIsoO_surf ha0 ha P).IsUnstableComponent x := by
  have : ConnectedSpace (gwIsoO_surf ha0 ha P).S :=
    inferInstanceAs (ConnectedSpace (GwIsoTT (gwIsoO_e ha0 ha P)))
  have hC : connectedComponent x = univ := PreconnectedSpace.connectedComponent_eq_univ x
  rintro (⟨h, -⟩ | ⟨-, h⟩)
  · exact gwIsoTT_not_simplyConnected_sub (gwIsoO_e ha0 ha P) hC h
  · have : (gwIsoO_surf ha0 ha P).marked 0 ∈
        (gwIsoO_surf ha0 ha P).special ∩ connectedComponent x :=
      ⟨Or.inl ⟨0, rfl⟩, by rw [hC]; trivial⟩
    rw [h] at this
    exact this

end Surf

/-! ## 4. `R_a` on every member of the family -/

section R

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (P : GwIsoTP)

local notation "SP" => GwIsoTT (gwIsoO_e ha0 ha P)

/-- **`R_a` as a diffeomorphism of `gwIsoO_surf P`**: `Φ_a⁻¹ ∘ (-) ∘ Φ_a`. -/
def gwIsoO_Rdiffeo : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) SP SP ∞ :=
  (gwIsoTT_diffeo (gwIsoO_e ha0 ha P)).trans
    ((gwIsoT_neg_diffeo P).trans (gwIsoTT_diffeo (gwIsoO_e ha0 ha P)).symm)

lemma gwIsoO_Rdiffeo_apply (x : SP) : gwIsoO_Rdiffeo ha0 ha P x = gwIsoT_Rsa a x := by
  change (gwIsoT_e ha0 ha).symm (-(gwIsoT_e ha0 ha x)) = gwIsoT_Rsa a x
  rw [Equiv.symm_apply_eq]
  exact (gwIsoT_Phi_Rsa ha0 ha x).symm

/-- The derivative of `R_a` is `-1` in the charts of `T_P`. -/
theorem gwIsoO_Rdiffeo_mfderiv (x : SP) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_Rdiffeo ha0 ha P) x = gwIsoT_mulL (-1) := by
  have hd : ∀ {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
      [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N]
      (d : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M N ∞) (y : M),
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) d y :=
    fun d y => (d.contMDiff y).mdifferentiableAt (by simp)
  rw [gwIsoO_Rdiffeo, Diffeomorph.coe_trans, Diffeomorph.coe_trans,
    mfderiv_comp x ((hd _ _).comp _ (hd _ _)) (hd _ _), mfderiv_comp _ (hd _ _) (hd _ _),
    gwIsoTT_mfderiv, gwIsoTT_mfderiv_symm, gwIsoT_neg_mfderiv]
  rfl

/-- **`R_a` is holomorphic for every `j(b)`.** -/
theorem gwIsoO_Rdiffeo_holo (x : SP) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_Rdiffeo ha0 ha P) x).comp
        ((gwIsoTT_j (gwIsoO_e ha0 ha P)).J x) =
      ((gwIsoTT_j (gwIsoO_e ha0 ha P)).J (gwIsoO_Rdiffeo ha0 ha P x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_Rdiffeo ha0 ha P) x) := by
  rw [gwIsoO_Rdiffeo_mfderiv, gwIsoTT_j_apply, gwIsoTT_j_apply]
  exact gwIsoT_mulL_Jc _

/-- **`R_a` as an automorphism of `gwIsoO_surf P`**, keeping `e₀`. -/
def gwIsoO_Rn : (gwIsoO_surf ha0 ha P).Iso (gwIsoO_surf ha0 ha P) where
  φ := gwIsoO_Rdiffeo ha0 ha P
  holo := gwIsoO_Rdiffeo_holo ha0 ha P
  marked _ := (gwIsoO_Rdiffeo_apply ha0 ha P (gwIsoT_mark a)).trans gwIsoT_Rsa_mark
  nodes := by
    change Sym2.map _ '' (∅ : Set (Sym2 SP)) = ∅
    exact image_empty _

lemma gwIsoO_Rn_apply (x : (gwIsoO_surf ha0 ha P).S) :
    (gwIsoO_Rn ha0 ha P).φ x = gwIsoT_Rsa a x :=
  gwIsoO_Rdiffeo_apply ha0 ha P x

theorem gwIsoO_Rn_ne_refl : gwIsoO_Rn ha0 ha P ≠ NodalSurface.Iso.refl _ := by
  intro h
  have h1 := congrArg (fun φ : (gwIsoO_surf ha0 ha P).Iso (gwIsoO_surf ha0 ha P) =>
    φ.φ (Sum.inr (⟨0, le_refl _, by linarith [four_lt_glLength ha0 ha]⟩, (0 : S1)) :
      gwIsoT_Sa a)) h
  exact gwIsoT_Rsa_ne ha0 ha 0 ((gwIsoO_Rn_apply ha0 ha P _).symm.trans h1)

/-- **The action of `ℤ/2 = {1, R}` on `gwIsoO_surf P`**; it acts trivially on the parameter. -/
def gwIsoO_dIso (g : Multiplicative (ZMod 2)) : (gwIsoO_surf ha0 ha P).Iso (gwIsoO_surf ha0 ha P) :=
  if Multiplicative.toAdd g = 0 then NodalSurface.Iso.refl _ else gwIsoO_Rn ha0 ha P

/-- On points, `g` acts as on `S_a` (`gwIsoT_dIso`), for every `P`. -/
lemma gwIsoO_dIso_apply (g : Multiplicative (ZMod 2)) (y : (gwIsoO_surf ha0 ha P).S) :
    (gwIsoO_dIso ha0 ha P g).φ y = (gwIsoT_dIso ha0 ha g).φ y := by
  unfold gwIsoO_dIso gwIsoT_dIso
  split_ifs
  · rfl
  · exact (gwIsoO_Rn_apply ha0 ha P y).trans (gwIsoT_Rn_apply ha0 ha y).symm

end R

/-! ## 5. Isomorphisms between members of the family -/

section Classify

variable {a a' : ℂ} {ha0 : a ≠ 0} {ha : ‖a‖ < 1 / 2} {ha0' : a' ≠ 0} {ha' : ‖a'‖ < 1 / 2}
  {P P' : GwIsoTP}

/-- **An isomorphism read in the tori**, `Φ_{a'} ∘ f ∘ Φ_a⁻¹ : T_P → T_{P'}`. -/
def gwIsoO_T (f : (gwIsoO_surf ha0 ha P).Iso (gwIsoO_surf ha0' ha' P')) :
    GwIsoTor P → GwIsoTor P' :=
  fun x => gwIsoTT_diffeo (gwIsoO_e ha0' ha' P')
    (f.φ ((gwIsoTT_diffeo (gwIsoO_e ha0 ha P)).symm x))

lemma gwIsoO_T_apply (f : (gwIsoO_surf ha0 ha P).Iso (gwIsoO_surf ha0' ha' P'))
    (x : gwIsoT_Sa a) : gwIsoO_T f (gwIsoO_e ha0 ha P x) = gwIsoO_e ha0' ha' P' (f.φ x) := by
  change gwIsoT_e ha0' ha' (f.φ ((gwIsoT_e ha0 ha).symm (gwIsoT_e ha0 ha x))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- `f` read in the tori is smooth, holomorphic and keeps `0`. -/
lemma gwIsoO_T_spec (f : (gwIsoO_surf ha0 ha P).Iso (gwIsoO_surf ha0' ha' P')) :
    (∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_T f) x) ∧
    (∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_T f) x).comp gwIsoT_Jc =
      gwIsoT_Jc.comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_T f) x)) ∧ gwIsoO_T f 0 = 0 := by
  set e := gwIsoTT_diffeo (gwIsoO_e ha0 ha P)
  set e' := gwIsoTT_diffeo (gwIsoO_e ha0' ha' P')
  have hs : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (e.symm : _ → GwIsoTT (gwIsoO_e ha0 ha P)) x :=
    fun x => (e.symm.contMDiff x).mdifferentiableAt (by simp)
  have hf : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) f.φ x := f.mdifferentiableAt
  have he : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (e' : GwIsoTT (gwIsoO_e ha0' ha' P') → _) x :=
    fun x => (e'.contMDiff x).mdifferentiableAt (by simp)
  have hd : ∀ x, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_T f) x := fun x =>
    (he _).comp x ((hf _).comp x (hs x))
  refine ⟨hd, fun x => ?_, ?_⟩
  · have h1 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e.symm : _ → GwIsoTT (gwIsoO_e ha0 ha P)) x
        (ContinuousLinearMap.id ℝ E2) := by
      have := (hs x).hasMFDerivAt
      rwa [gwIsoTT_mfderiv_symm] at this
    have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (e' : GwIsoTT (gwIsoO_e ha0' ha' P') → _)
        (f.φ (e.symm x)) (ContinuousLinearMap.id ℝ E2) :=
      (he (f.φ (e.symm x))).hasMFDerivAt.congr_mfderiv (gwIsoTT_mfderiv _ _)
    have h2 := (hf (e.symm x)).hasMFDerivAt
    have H : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_T f) x _ := h3.comp x (h2.comp x h1)
    rw [H.mfderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    exact congrArg (fun T => T v) (f.holo (e.symm x))
  · have h0 : (gwIsoT_e ha0 ha).symm 0 = gwIsoT_mark a :=
      (Equiv.symm_apply_eq _).2 gwIsoT_Phi_mark.symm
    change gwIsoT_e ha0' ha' (f.φ ((gwIsoT_e ha0 ha).symm 0)) = 0
    rw [h0]
    have hm := f.marked 0
    change f.φ (gwIsoT_mark a) = gwIsoT_mark a' at hm
    rw [hm]
    exact gwIsoT_Phi_mark

lemma gwIsoO_T_symm (f : (gwIsoO_surf ha0 ha P).Iso (gwIsoO_surf ha0' ha' P'))
    (x : GwIsoTor P) : gwIsoO_T f.symm (gwIsoO_T f x) = x := by
  have h1 : ((gwIsoT_e ha0' ha').symm (gwIsoT_e ha0' ha' (f.φ ((gwIsoT_e ha0 ha).symm x))) :
      (gwIsoO_surf ha0' ha' P').S) = f.φ ((gwIsoT_e ha0 ha).symm x) :=
    (gwIsoT_e ha0' ha').symm_apply_apply _
  change gwIsoT_e ha0 ha (f.φ.symm ((gwIsoT_e ha0' ha').symm
    (gwIsoT_e ha0' ha' (f.φ ((gwIsoT_e ha0 ha).symm x))))) = x
  rw [h1]
  exact (congrArg (gwIsoT_e ha0 ha) (f.φ.symm_apply_apply _)).trans (Equiv.apply_symm_apply _ x)

/-- **An isomorphism `gwIsoO_surf_a P → gwIsoO_surf_{a'} P'` is induced by `ζ ↦ ±ζ` on the
tori, and the tori have the same `L` and the same `ϑ` modulo `ℤ`** (`L' > 1`). -/
theorem gwIsoO_T_classify (hP' : 1 < P'.L)
    (f : (gwIsoO_surf ha0 ha P).Iso (gwIsoO_surf ha0' ha' P')) :
    (P.L = P'.L ∧ ∃ m : ℤ, P.ϑ = P'.ϑ + m) ∧
      ((∀ ζ, gwIsoO_T f (gwIsoT_pi _ ζ) = gwIsoT_pi _ ζ) ∨
        ∀ ζ, gwIsoO_T f (gwIsoT_pi _ ζ) = gwIsoT_pi _ (-ζ)) := by
  obtain ⟨hF, hJ, h0⟩ := gwIsoO_T_spec f
  obtain ⟨hF', hJ', h0'⟩ := gwIsoO_T_spec f.symm
  exact gwIsoF_classify hP' hF hJ h0 hF' hJ' h0' (gwIsoO_T_symm f)

end Classify

section Dom

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

/-- **The automorphisms of `gwIsoO_surf P` are `1` and `R_a`** (`L > 1`). -/
theorem gwIsoO_aut_cases {P : GwIsoTP} (hP : 1 < P.L)
    (f : (gwIsoO_surf ha0 ha P).Iso (gwIsoO_surf ha0 ha P)) :
    f = NodalSurface.Iso.refl _ ∨ f = gwIsoO_Rn ha0 ha P := by
  obtain ⟨-, h | h⟩ := gwIsoO_T_classify hP f
  · left
    have hT : ∀ y, gwIsoO_T f y = y := fun y => by
      obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective _ y
      exact h ζ
    refine NodalSurface.Iso.ext fun x => ?_
    apply (gwIsoO_e ha0 ha P).injective
    exact (gwIsoO_T_apply f x).symm.trans (hT _)
  · right
    have hT : ∀ y, gwIsoO_T f y = -y := fun y => by
      obtain ⟨ζ, rfl⟩ := gwIsoT_pi_surjective _ y
      rw [h ζ, map_neg]
    refine NodalSurface.Iso.ext fun x => ?_
    rw [gwIsoO_Rn_apply]
    apply (gwIsoO_e ha0 ha P).injective
    exact (gwIsoO_T_apply f x).symm.trans ((hT _).trans (gwIsoT_Phi_Rsa ha0 ha x).symm)

/-- **`(S_a, j(b)) ≅ (S_a, j(b'))` forces `b = b'`** for `|b|, |b'| < 1/4`. -/
theorem gwIsoO_dom_eq {b b' : ℂ} (hb : ‖b‖ < 1 / 4) (hb' : ‖b'‖ < 1 / 4)
    (f : (gwIsoO_dom ha0 ha b).Iso (gwIsoO_dom ha0 ha b')) : b = b' := by
  obtain ⟨⟨hL, m, hϑ⟩, -⟩ := gwIsoO_T_classify (gwIsoO_one_lt_L ha0 ha hb') f
  rw [gwIsoO_P_L ha0 ha hb, gwIsoO_P_L ha0 ha hb'] at hL
  rw [gwIsoO_P_ϑ, gwIsoO_P_ϑ] at hϑ
  have him := (abs_le.1 (Complex.abs_im_le_norm b))
  have him' := (abs_le.1 (Complex.abs_im_le_norm b'))
  have hm1 : (m : ℝ) < 1 := by linarith
  have hm2 : (-1 : ℝ) < m := by linarith
  have hm0 : m = 0 := by
    have : m < 1 := by exact_mod_cast hm1
    have : -1 < m := by exact_mod_cast hm2
    omega
  rw [hm0, Int.cast_zero, add_zero] at hϑ
  exact Complex.ext (by linarith) (by linarith)

/-- The automorphisms of `(S_a, j(b), e₀)`, `|b| < 1/4`: `1` and `R_a`. -/
theorem gwIsoO_dom_aut {b : ℂ} (hb : ‖b‖ < 1 / 4)
    (f : (gwIsoO_dom ha0 ha b).Iso (gwIsoO_dom ha0 ha b)) :
    f = NodalSurface.Iso.refl _ ∨ f = gwIsoO_Rn ha0 ha (gwIsoO_P a b) :=
  gwIsoO_aut_cases ha0 ha (gwIsoO_one_lt_L ha0 ha hb) f

/-- **`(S_a, j(b), e₀)` has exactly two automorphisms**, `|b| < 1/4`. -/
theorem gwIsoO_dom_card_aut {b : ℂ} (hb : ‖b‖ < 1 / 4) :
    Nat.card ((gwIsoO_dom ha0 ha b).Iso (gwIsoO_dom ha0 ha b)) = 2 := by
  rw [Nat.card_eq_two_iff]
  refine ⟨NodalSurface.Iso.refl _, gwIsoO_Rn ha0 ha _, (gwIsoO_Rn_ne_refl ha0 ha _).symm, ?_⟩
  ext f
  simp only [mem_insert_iff, mem_singleton_iff, mem_univ, iff_true]
  exact gwIsoO_dom_aut ha0 ha hb f

/-- Finitely many isomorphisms between two members of the family, `|b|, |b'| < 1/4`. -/
lemma gwIsoO_dom_finite {b b' : ℂ} (hb : ‖b‖ < 1 / 4) (hb' : ‖b'‖ < 1 / 4) :
    Finite ((gwIsoO_dom ha0 ha b).Iso (gwIsoO_dom ha0 ha b')) := by
  by_cases h : b = b'
  · subst h
    exact Nat.finite_of_card_ne_zero (by rw [gwIsoO_dom_card_aut ha0 ha hb]; norm_num)
  · have : IsEmpty ((gwIsoO_dom ha0 ha b).Iso (gwIsoO_dom ha0 ha b')) :=
      ⟨fun f => h (gwIsoO_dom_eq ha0 ha hb hb' f)⟩
    infer_instance

end Dom

/-! ## 6. The glued tori `S_a` against the family at `a₀` -/

section Shape

variable {a₀ : ℂ} (ha0 : a₀ ≠ 0) (ha : ‖a₀‖ < 1 / 2)

/-- **The shape of `S_a` relative to `S_{a₀}`**: `τ(a) - τ₀ = (R(a) - R(a₀)) + i(ϑ(a) - ϑ(a₀))`,
with `τ(a) = R(a) + 2 + iϑ(a)` the period of `S_a ≅ ℂ / (iℤ + τ(a)ℤ)`. -/
def gwIsoO_shape (a₀ a : ℂ) : ℂ := ⟨glLength a - glLength a₀, glTwist a - glTwist a₀⟩

/-- **`S_a ≅ (S_{a₀}, j(b))` forces `τ(a) ≡ τ₀ + b mod iℤ`**: `R(a) = R(a₀) + Re b` and
`ϑ(a) ≡ ϑ(a₀) + Im b mod ℤ`, and the isomorphism reads `ζ ↦ ±ζ` on the tori. -/
theorem gwIsoO_shape_of_iso {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) {b : ℂ}
    (hb : ‖b‖ < 1 / 4) (f : (gwIsoT_surf ha0' ha').Iso (gwIsoO_dom ha0 ha b)) :
    (glLength a = glLength a₀ + b.re ∧ ∃ m : ℤ, glTwist a = glTwist a₀ + b.im + m) ∧
      ((∀ ζ, gwIsoO_T (P := gwIsoT_P a) f (gwIsoT_pi _ ζ) = gwIsoT_pi _ ζ) ∨
        ∀ ζ, gwIsoO_T (P := gwIsoT_P a) f (gwIsoT_pi _ ζ) = gwIsoT_pi _ (-ζ)) := by
  obtain ⟨⟨hL, m, hϑ⟩, hc⟩ :=
    gwIsoO_T_classify (P := gwIsoT_P a) (gwIsoO_one_lt_L ha0 ha hb) f
  rw [gwIsoT_P_L ha0' ha', gwIsoO_P_L ha0 ha hb] at hL
  rw [gwIsoO_P_ϑ] at hϑ
  exact ⟨⟨by linarith, m, hϑ⟩, hc⟩

include ha0 ha in
/-- For `b = τ(a) - τ₀` the torus parameters agree: `T_b = T_{τ(a)}`. -/
lemma gwIsoO_P_shape {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    gwIsoO_P a₀ (gwIsoO_shape a₀ a) = gwIsoT_P a := by
  have h4 := four_lt_glLength ha0 ha
  have h4' := four_lt_glLength ha0' ha'
  refine gwIsoO_TP_ext ?_ ?_
  · change max ((gwIsoT_P a₀).L + (glLength a - glLength a₀)) 1 = (gwIsoT_P a).L
    rw [gwIsoT_P_L ha0 ha, gwIsoT_P_L ha0' ha', max_eq_left (by linarith)]
    ring
  · change glTwist a₀ + (glTwist a - glTwist a₀) = glTwist a
    ring

/-- The identity of `S¹ × S¹` between two equal sets of parameters, as a diffeomorphism. -/
def gwIsoO_torEq {P Q : GwIsoTP} (h : P = Q) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTor P) (GwIsoTor Q) ∞ := by
  subst h
  exact Diffeomorph.refl _ _ _

lemma gwIsoO_torEq_apply {P Q : GwIsoTP} (h : P = Q) (x : GwIsoTor P) :
    gwIsoO_torEq h x = (x : GwIsoTor Q) := by
  subst h
  rfl

lemma gwIsoO_torEq_mfderiv {P Q : GwIsoTP} (h : P = Q) (x : GwIsoTor P) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_torEq h) x = ContinuousLinearMap.id ℝ E2 := by
  subst h
  exact mfderiv_id

/-- The identity on the torus `T_{τ(a)}`, read through `Φ_a` and `Φ_{a₀}`, as a
diffeomorphism `S_a → (S_{a₀}, j(τ(a) - τ₀))`. -/
def gwIsoO_shapeDiffeo {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GwIsoTT (gwIsoT_e ha0' ha'))
      (GwIsoTT (gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoO_shape a₀ a)))) ∞ :=
  (gwIsoTT_diffeo (gwIsoT_e ha0' ha')).trans ((gwIsoO_torEq
    (gwIsoO_P_shape ha0 ha ha0' ha').symm).trans
      (gwIsoTT_diffeo (gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoO_shape a₀ a)))).symm)

/-- Its derivative is the identity in the charts. -/
lemma gwIsoO_shapeDiffeo_mfderiv {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    (x : GwIsoTT (gwIsoT_e ha0' ha')) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_shapeDiffeo ha0 ha ha0' ha') x =
      ContinuousLinearMap.id ℝ E2 := by
  have hd : ∀ {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M]
      [IsManifold 𝓘(ℝ, E2) ∞ M] [TopologicalSpace N] [ChartedSpace E2 N]
      [IsManifold 𝓘(ℝ, E2) ∞ N] (d : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M N ∞) (y : M),
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) d y :=
    fun d y => (d.contMDiff y).mdifferentiableAt (by simp)
  rw [gwIsoO_shapeDiffeo, Diffeomorph.coe_trans, Diffeomorph.coe_trans,
    mfderiv_comp x ((hd _ _).comp _ (hd _ _)) (hd _ _), mfderiv_comp _ (hd _ _) (hd _ _),
    gwIsoTT_mfderiv, gwIsoTT_mfderiv_symm, gwIsoO_torEq_mfderiv]
  rfl

lemma gwIsoO_shapeDiffeo_holo {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2)
    (x : GwIsoTT (gwIsoT_e ha0' ha')) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_shapeDiffeo ha0 ha ha0' ha') x).comp
        ((gwIsoTT_j (gwIsoT_e ha0' ha')).J x) =
      ((gwIsoTT_j (gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoO_shape a₀ a)))).J
          (gwIsoO_shapeDiffeo ha0 ha ha0' ha' x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoO_shapeDiffeo ha0 ha ha0' ha') x) := by
  rw [gwIsoO_shapeDiffeo_mfderiv, gwIsoTT_j_apply, gwIsoTT_j_apply]
  rfl

/-- **The isomorphism `S_a ≅ (S_{a₀}, j(τ(a) - τ₀))`**: the identity on the torus `T_{τ(a)}`,
read through `Φ_a` and `Φ_{a₀}`. -/
def gwIsoO_isoShape {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) :
    (gwIsoT_surf ha0' ha').Iso (gwIsoO_dom ha0 ha (gwIsoO_shape a₀ a)) where
  φ := gwIsoO_shapeDiffeo ha0 ha ha0' ha'
  holo := gwIsoO_shapeDiffeo_holo ha0 ha ha0' ha'
  marked _ := by
    change (gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoO_shape a₀ a))).symm
      (gwIsoO_torEq (gwIsoO_P_shape ha0 ha ha0' ha').symm (gwIsoT_e ha0' ha' (gwIsoT_mark a))) =
        gwIsoT_mark a₀
    rw [Equiv.symm_apply_eq, gwIsoO_torEq_apply]
    exact (gwIsoT_Phi_mark (a := a)).trans (gwIsoT_Phi_mark (a := a₀)).symm
  nodes := by
    change Sym2.map _ '' (∅ : Set (Sym2 (gwIsoT_Sa a))) = ∅
    exact image_empty _

/-- **On the tori, `gwIsoO_isoShape` is the identity**: `Φ_{a₀}(φ x) = Φ_a(x)`. -/
lemma gwIsoO_isoShape_apply {a : ℂ} (ha0' : a ≠ 0) (ha' : ‖a‖ < 1 / 2) (x : gwIsoT_Sa a) :
    gwIsoT_e ha0 ha ((gwIsoO_isoShape ha0 ha ha0' ha').φ x) = gwIsoT_e ha0' ha' x := by
  change gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoO_shape a₀ a))
    ((gwIsoO_e ha0 ha (gwIsoO_P a₀ (gwIsoO_shape a₀ a))).symm
      (gwIsoO_torEq (gwIsoO_P_shape ha0 ha ha0' ha').symm (gwIsoT_e ha0' ha' x))) = _
  rw [Equiv.apply_symm_apply]
  exact gwIsoO_torEq_apply _ _

/-- At `a = a₀` the shape is `0`. -/
lemma gwIsoO_shape_self : gwIsoO_shape a₀ a₀ = 0 := by
  apply Complex.ext <;> simp [gwIsoO_shape]

/-- **Witness** at `a₀ = 1/4`: the hypotheses hold; `(S_{a₀}, j(0)) = S_{a₀}`; for every
`|b| < 1/4` the automorphisms of `(S_{a₀}, j(b), e₀)` are `1` and `R_{a₀} ≠ 1`; and the members
of the family are pairwise non-isomorphic. -/
theorem gwIsoO_dom_witness :
    ∃ (h0 : (1 / 4 : ℂ) ≠ 0) (h : ‖(1 / 4 : ℂ)‖ < 1 / 2),
      gwIsoO_dom h0 h 0 = gwIsoT_surf h0 h ∧
      (∀ b : ℂ, ‖b‖ < 1 / 4 →
        Nat.card ((gwIsoO_dom h0 h b).Iso (gwIsoO_dom h0 h b)) = 2 ∧
        gwIsoO_Rn h0 h (gwIsoO_P (1 / 4) b) ≠ NodalSurface.Iso.refl _) ∧
      ∀ b b' : ℂ, ‖b‖ < 1 / 4 → ‖b'‖ < 1 / 4 →
        Nonempty ((gwIsoO_dom h0 h b).Iso (gwIsoO_dom h0 h b')) → b = b' :=
  ⟨gwIsoT_quarter_ne, gwIsoT_norm_quarter, gwIsoO_dom_zero _ _, fun _ hb =>
    ⟨gwIsoO_dom_card_aut _ _ hb, gwIsoO_Rn_ne_refl _ _ _⟩,
    fun _ _ hb hb' ⟨f⟩ => gwIsoO_dom_eq _ _ hb hb' f⟩

end Shape

end GWMemoir

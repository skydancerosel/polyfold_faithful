import GWMemoir.P1NSmTo6

/-!
# The ghost-bubble chart and the smooth chart: the Möbius family and the transferred sections

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and Lemma 3.17 (p. 72), for the chart map `N_s → Ψ_sm` of `GWMemoir.P1NSmTo2`.

Over `a ≠ 0` the object of `N_s` at `(a, η)`, read on `sphere3` through the Möbius map
`M_{W(a)}` with `eᵢ ↦ w(a)ᵢ` (`p1nstW`), is `y ↦ M_c(⊕_a exp(η)(Θ_a y))` with

  `Θ_a = Ψ_a⁻¹ ∘ M_{W(a)} = M_{c(a)}⁻¹ ∘ M_{W(a)}`,

the point of the first sphere of the glued surface (in the coordinates of `p1NGl`) at which the
sphere model is read.  Only one point of `W(a)` moves with `a`: the marked points of the sphere
model are `e₀, -e₂, e₂, k(a) = χ⁻¹(κ(c(a)))` (`nodeSa_marked`).

* `p1nsK`, `p1nsMk`: the marked points with the smooth `c = t4kc`, equal to `nodeSa_marked` for
  `a ≠ 0` (`p1nsMk_eq`), `C^∞` on `0 < |a| < 1/2` (`contMDiffAt_p1nsMk`);
* `p1nsW s a`: the triple `W(a)`, a point of `Conf₃` for every `a` (`p1nsW_eq`), `C^∞` in `a`
  on `0 < |a| < 1/2` (**`contMDiffAt_p1nsW`**), and `(a, y) ↦ M_{W(a)}(y)` jointly
  (`contMDiffAt_p1nsMob`);
* `p1nsMW s a = M_{W(a)}`, `p1nsTh s a = Θ_a` as diffeomorphisms of `S²`, jointly smooth
  (`contMDiffAt_p1nsThf`).

Families of sc-operators in the class `IsScFam n` for every `n` (Theorem 2.55 near `a₀ ≠ 0`):

* **`p1ns_exists_mwFam`**, **`p1ns_exists_thFam`**: on the blocks of a constant atlas of
  `sphere3`, `η ↦ η ∘ M_{W(a)}` and `η ↦ η ∘ Θ_a` (`t4r4_exists_blockFam`);
* **`p1ns_exists_zFam`**: from the blocks of a constant atlas of `twoSpheres` (standard necks,
  glueing charts) to the blocks of a constant atlas of `sphere3`, a family mapping the
  representatives of a continuous matching `ζ` to those of `y ↦ nodeSec_G a ζ (Θ_a y)` (the
  linear glueing of `GWMemoir.Torus4GlobF4`, `t4k_fwdFam_core`, followed by `M_{W(a)}`);
* **`p1ns_exists_aFam`**: the same spaces, mapping the representatives of `η` to those of
  `y ↦ φ(Θ_a y) η(Θ_a y)₁ + (1 - φ(Θ_a y)) η(e₂)₁` on the first sphere, for a smooth `φ`
  vanishing near `e₂` (`t4kk_transOut_side`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The moving triple and the Möbius family -/

section Tri

/-- The moving marked point `k(a) = χ⁻¹(κ(c(a)))`, with the smooth `c = t4kc`. -/
def p1nsK (a : ℂ) : S2 := nodeU_chart.symm (nodeSa_kappa (t4kc a))

/-- The four marked points of the sphere model, with the smooth `c = t4kc`. -/
def p1nsMk (a : ℂ) : Fin 4 → S2 := ![pt 0, -pt 2, pt 2, p1nsK a]

lemma p1nsMk_eq {a : ℂ} (ha : a ≠ 0) (j : Fin 4) : p1nsMk a j = nodeSa_marked a j := by
  fin_cases j <;> simp [p1nsMk, nodeSa_marked, p1nsK, t4kc_eq ha]

lemma contDiffAt_nodeSa_kappa {c : ℂ} (hc : 1 - c ^ 2 ≠ 0) : ContDiffAt ℝ ∞ nodeSa_kappa c := by
  have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => -2 * Complex.I * z) c :=
    contDiffAt_const.mul contDiffAt_id
  have h2 : ContDiffAt ℝ ∞ (fun z : ℂ => 1 - z ^ 2) c :=
    contDiffAt_const.sub (contDiffAt_id.pow 2)
  refine (h1.mul (h2.inv hc)).congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  simp [nodeSa_kappa, div_eq_mul_inv]

lemma contMDiffAt_p1nsK {a : ℂ} (ha : a ∈ t4kΛ) : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ p1nsK a := by
  have hc : ‖t4kc a‖ < 1 := by
    rw [t4kc_eq ha.1]; exact (nodeSa_norm_c_lt ha.1 ha.2).trans (by norm_num)
  have hκ : ContDiffAt ℝ ∞ (fun a => nodeSa_kappa (t4kc a)) a :=
    (contDiffAt_nodeSa_kappa (nodeSa_one_sub_sq_ne hc)).comp a t4kc_contDiff.contDiffAt
  exact (contMDiff_holChart_symm (-1) (by norm_num)).contMDiffAt.comp a hκ.contMDiffAt

lemma contMDiffAt_p1nsMk {a : ℂ} (ha : a ∈ t4kΛ) (j : Fin 4) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) ∞ (fun a => p1nsMk a j) a := by
  fin_cases j
  · exact contMDiffAt_const
  · exact contMDiffAt_const
  · exact contMDiffAt_const
  · exact contMDiffAt_p1nsK ha

open Classical in
/-- **The triple `W(a)`** of the marked points of the sphere model in stratum `s` (`p1nstW`),
extended by the standard triple off `0 < |a| < 1/2`. -/
def p1nsW (s : Fin 3) (a : ℂ) : p1Conf3 :=
  if h : a ∈ t4kΛ then p1nstW s a h.1 h.2 else p1Std

lemma p1nsW_eq (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) : p1nsW s a = p1nstW s a ha.1 ha.2 := by
  rw [p1nsW, dif_pos ha]

lemma p1nsW_val (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) :
    ((p1nsW s a : p1Conf3) : S2 × S2 × S2) =
      (p1nsMk a (p1NLab s 0), p1nsMk a (p1NLab s 1), p1nsMk a (p1NLab s 2)) := by
  rw [p1nsW_eq s ha, p1nsMk_eq ha.1, p1nsMk_eq ha.1, p1nsMk_eq ha.1]
  rfl

/-- **`a ↦ W(a)` is `C^∞`** into `Conf₃` on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1nsW (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) :
    ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞ (p1nsW s) a := by
  rw [← ContMDiffAt.subtypeVal_comp_iff]
  have hv : ContMDiffAt 𝓘(ℝ, ℂ) p1I3 ∞
      (fun a => (p1nsMk a (p1NLab s 0), p1nsMk a (p1NLab s 1), p1nsMk a (p1NLab s 2))) a :=
    (contMDiffAt_p1nsMk ha _).prodMk ((contMDiffAt_p1nsMk ha _).prodMk (contMDiffAt_p1nsMk ha _))
  refine hv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_t4kΛ.mem_nhds ha] with a' ha'
  exact p1nsW_val s ha'

/-- **`(a, y) ↦ M_{W(a)}(y)` is jointly `C^∞`** on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1nsMob (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × S2 => p1Mob (p1nsW s q.1) q.2) (a, y) := by
  have hp : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × S2 => ((p1nsW s q.1, q.2) : p1Conf3 × S2)) (a, y) :=
    ((contMDiffAt_p1nsW s ha).comp (a, y) contMDiffAt_fst).prodMk contMDiffAt_snd
  have h : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞
      ((fun q : p1Conf3 × S2 => p1Mob q.1 q.2) ∘
        (fun q : ℂ × S2 => ((p1nsW s q.1, q.2) : p1Conf3 × S2))) (a, y) :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) (a, y) (contMDiff_p1Mob _) hp
  exact h

/-- **`M_{W(a)}`** as a diffeomorphism of `S²`. -/
def p1nsMW (s : Fin 3) (a : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  p1MAutDiffeo (p1MobAut (p1nsW s a))

@[simp] lemma p1nsMW_apply (s : Fin 3) (a : ℂ) (y : S2) : p1nsMW s a y = p1Mob (p1nsW s a) y :=
  rfl

/-- **`Θ_a = M_{c(a)}⁻¹ ∘ M_{W(a)}`** as a diffeomorphism of `S²`. -/
def p1nsTh (s : Fin 3) (a : ℂ) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ :=
  (p1nsMW s a).trans (t4kM a).symm

lemma p1nsTh_apply (s : Fin 3) (a : ℂ) (y : S2) :
    p1nsTh s a y = (t4kM a).symm (p1Mob (p1nsW s a) y) := rfl

lemma p1nsTh_eq (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    p1nsTh s a y = nodeSa_mobInv (nodeSa_c a) (p1Mob (p1nstW s a ha.1 ha.2) y) := by
  rw [p1nsTh_apply, t4kM_symm_eq ha, p1nsW_eq s ha]

/-- The joint map of `Θ_a`. -/
def p1nsThf (s : Fin 3) (q : ℂ × S2) : S2 := t4kMif (q.1, p1Mob (p1nsW s q.1) q.2)

lemma p1nsTh_eq_f (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    p1nsTh s a y = p1nsThf s (a, y) :=
  t4kM_symm_apply ha _

/-- **`(a, y) ↦ Θ_a(y)` is jointly `C^∞`** on `0 < |a| < 1/2`. -/
theorem contMDiffAt_p1nsThf (s : Fin 3) {a : ℂ} (ha : a ∈ t4kΛ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ (p1nsThf s) (a, y) :=
  t4k_comp_contMDiffAt (g := fun q : ℂ × S2 => p1Mob (p1nsW s q.1) q.2) (f := t4kMif)
    (contMDiffAt_p1nsMob s ha y) (t4kMif_contMDiffAt ha _)

end Tri

/-! ## 2. The Möbius families on the blocks of a constant atlas of `sphere3` -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}

/-- **The family `η ↦ η ∘ M_{W(a)}`** on the blocks of a constant atlas of `sphere3`, near every
`a₀` with `0 < |a₀| < 1/2`. -/
theorem p1ns_exists_mwFam (s : Fin 3) (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
    (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1Mob (p1nsW s a) y)) (U a 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := fun q : ℂ × S2 => p1Mob (p1nsW s q.1) q.2) (N := p1nsMW s)
    (fun _ hκ y => contMDiffAt_p1nsMob s hκ y) (fun _ _ _ => rfl) As δs h0s hmonos ha₀

/-- **The family `η ↦ η ∘ Θ_a`** on the blocks of a constant atlas of `sphere3`, near every `a₀`
with `0 < |a₀| < 1/2`. -/
theorem p1ns_exists_thFam (s : Fin 3) (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
    (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1nsTh s a y)) (U a 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := p1nsThf s) (N := p1nsTh s)
    (fun _ hκ y => contMDiffAt_p1nsThf s hκ y) (fun _ hκ y => p1nsTh_eq_f s hκ y) As δs h0s
    hmonos ha₀

end Fam

/-! ## 3. The glued section and the section of the first sphere, moved by `Θ_a` -/

/-- Representatives of equal sections. -/
lemma p1ns_isRep_congr {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
    {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {f g : Section E X} (e : f = g) {w : (blocks A δ h0 hmono) 0} (h : IsRep (A := A) f w) :
    IsRep (A := A) g w :=
  e ▸ h

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The glued section read through `Θ_a`**: near every `a₀` with `0 < |a₀| < a₁ ≤ 1/2`, a
family `Z(a)` from the blocks of an atlas of `twoSpheres` (standard necks, glueing charts) to the
blocks of an atlas of `sphere3`, in the class `IsScFam n` for every `n`, mapping the
representatives of a continuous matching `ζ` to those of `y ↦ nodeSec_G a ζ (Θ_a y)`. -/
theorem p1ns_exists_zFam (s : Fin 3) (hA : IsStdNeck A) (hG : GlueCharts A) {a₁ : ℝ}
    (ha₁' : a₁ ≤ 1 / 2) {a₀ : ℂ} (ha₀ : a₀ ≠ 0) (ha₁ : ‖a₀‖ < a₁) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ (∀ a ∈ B, a ∈ t4kΛ ∧ ‖a‖ < a₁) ∧
      ∃ Z : ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Z) ∧
        ∀ a ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (ζ : Section E twoSpheres), IsRep ζ v →
          Continuous ζ → IsMatchingSection twoSpheres ζ →
            IsRep (A := As) (fun y => nodeSec_G stdCutoff a ζ (p1nsTh s a y)) (Z a 0 v) := by
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁, F, hF, hFr⟩ :=
    t4k_fwdFam_core As δs h0s hmonos A δ h0 hmono (t4kk_transOut hA hG) ha₀ ha₁ ha₁'
  have ha₀Λ : a₀ ∈ t4kΛ := ⟨ha₀, ha₁.trans_le ha₁'⟩
  obtain ⟨B₂, hB₂o, ha₀B₂, hB₂Λ, U, hU, hUr⟩ := p1ns_exists_mwFam s As δs h0s hmonos ha₀Λ
  set hd := sphere3_sectionsDense q' As δs h0s hmonos
  refine ⟨B₁ ∩ B₂, hB₁o.inter hB₂o, ⟨ha₀B₁, ha₀B₂⟩, fun a ha => ⟨hB₂Λ ha.2, (hB₁ a ha.1).2⟩,
    fun a => (U a).comp (hd.inclOp.comp ((F a).comp (ScOperator.id _))), fun n => ?_,
    fun a ha v ζ hr hc hm => ?_⟩
  · exact IsScFam.comp (hB₁o.inter hB₂o) ((hU n).mono inter_subset_right)
      (((hF n).sandwich hd.inclOp (ScOperator.id _)).mono inter_subset_left)
  · have hx := (torusEta_spec (F a 0 v)).2.1
    rw [hFr a ha.1 v ζ hr hc hm] at hx
    have hy := hUr a ha.2 _ _ hx
    have hΛ : a ∈ t4kΛ := hB₂Λ ha.2
    have e : (fun y => nodeSec_G stdCutoff a ζ (nodeSa_mobInv (nodeSa_c a)
        (p1Mob (p1nsW s a) y))) = fun y => nodeSec_G stdCutoff a ζ (p1nsTh s a y) := by
      funext y
      rw [p1nsTh_apply, t4kM_symm_eq hΛ]
    exact p1ns_isRep_congr e hy

/-- **The section of the first sphere read through `Θ_a`**: for `φ` smooth on `S²` and
vanishing near `e₂`, near every `a₀` with `0 < |a₀| < 1/2`, a family `A(a)` from the blocks of
an atlas of `twoSpheres` (standard necks, glueing charts) to the blocks of an atlas of
`sphere3`, in the class `IsScFam n` for every `n`, mapping the representatives of `η` to those of
`y ↦ φ(Θ_a y) η₁(Θ_a y) + (1 - φ(Θ_a y)) η₁(e₂)`, `η₁` the restriction of `η` to the first
sphere. -/
theorem p1ns_exists_aFam (s : Fin 3) (hA : IsStdNeck A) (hG : GlueCharts A)
    (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) {a₀ : ℂ}
    (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ Ac : ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Ac) ∧
        ∀ a ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (η : Section E twoSpheres), IsRep η v →
          IsRep (A := As) (fun y => φ (p1nsTh s a y) • η (Sum.inl (p1nsTh s a y)) +
            (1 - φ (p1nsTh s a y)) • η (Sum.inl (pt 2))) (Ac a 0 v) := by
  obtain ⟨H, hH⟩ := t4kk_transOut_side As δs h0s hmonos A δ h0 hmono hA hG true φ hφ
  obtain ⟨B, hBo, ha₀B, hBΛ, U, hU, hUr⟩ := p1ns_exists_thFam s As δs h0s hmonos ha₀
  refine ⟨B, hBo, ha₀B, hBΛ, fun a => (U a).comp H, fun n => ?_, fun a ha v η hr => ?_⟩
  · exact IsScFam.comp hBo (hU n) (isScFam_const n B H)
  · have h1 := hUr a ha _ _ (hH η v hr)
    have e : (fun y => φ (p1nsTh s a y) • η (t4kkι true (p1nsTh s a y)) +
        (1 - φ (p1nsTh s a y)) • η (t4kkι true (pt 2))) = fun y =>
          φ (p1nsTh s a y) • η (Sum.inl (p1nsTh s a y)) +
            (1 - φ (p1nsTh s a y)) • η (Sum.inl (pt 2)) := rfl
    have h2 := p1ns_isRep_congr e h1
    exact h2

end Glue

/-! ## 4. The hypotheses are met -/

/-- **The hypotheses of `p1ns_exists_zFam` and `p1ns_exists_aFam` are met**: the constant atlas
of an atlas of `twoSpheres` with standard necks and glueing charts (`p1n_exists_atlas`) has
standard necks and glueing charts, and the cut-off `1 - cut_{4/5, 9/10}` of the height vanishes
near `e₂`, equals `1` for height `≤ 4/5`, and the set `0 < |a| < 1/2` is nonempty. -/
theorem p1ns_fam_witness :
    (∃ A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2)),
      IsStdNeck (p1nsCst E2 A) ∧ GlueCharts (p1nsCst E2 A)) ∧
    (∀ᶠ y in 𝓝 (pt 2), p1nsCutS' (4 / 5) (9 / 10) y = 0) ∧
    (∀ y, p1nsHt y ≤ 4 / 5 → p1nsCutS' (4 / 5) (9 / 10) y = 1) ∧
    ((1 / 4 : ℂ) ∈ t4kΛ) := by
  obtain ⟨A, hA, -, hG, -⟩ := p1n_exists_atlas
  refine ⟨⟨A, p1nsCst_isStdNeck hA, p1nsCst_glueCharts hG⟩, ?_, fun y hy => ?_, ?_⟩
  · have hc : Continuous p1nsHt := contMDiff_p1nsHt.continuous
    have hm : ∀ᶠ y in 𝓝 (pt 2), (9 / 10 : ℝ) < p1nsHt y :=
      hc.continuousAt.eventually (lt_mem_nhds (by rw [p1nsHt_pt2]; norm_num))
    filter_upwards [hm] with y hy
    change 1 - p1nsCut (4 / 5) (9 / 10) y = 0
    rw [p1nsCut_eq_one (by norm_num) hy.le, sub_self]
  · change 1 - p1nsCut (4 / 5) (9 / 10) y = 1
    rw [p1nsCut_eq_zero (by norm_num) hy, sub_zero]
  · refine ⟨by norm_num, ?_⟩
    rw [norm_div, norm_one]; norm_num

end GWMemoir

import GWMemoir.P1TSmTo4

/-!
# The charts at `D₁₂₃` and the smooth chart: the two-parameter families of Theorem 2.55

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.55 (p. 56) and
Lemma 3.17 (p. 72), for the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

The families of Theorem 2.55 (`t4r4_exists_blockFam`) have one complex parameter.  The map
`Θ_T(a, κ) = S_a ∘ M_{V(κ)}` (`GWMemoir.P1TSmTo4`) is a composite of a map in `a` and a map in
`κ`; the two families, pulled back to `ℂ × ℂ` along the projections (`IsScFam.comp_clm`), compose
(`IsScFam.comp`) to a family in `(a, κ)` in the class `IsScFam n` for every `n`.

* `p1ts_exists_sFam`, `p1ts_exists_msFam`, `p1ts_exists_vFam`: the one-parameter families of
  `η ↦ η ∘ S_a`, `η ↦ η ∘ M_{c(a)} ∘ S_a`, `η ↦ η ∘ M_{V(κ)}`;
* `p1ts_fam_pair`: the composite of a family in `a` and a family in `κ`;
* **`p1ts_exists_thFam`**: the family `η ↦ η ∘ Θ_T(a, κ)` near every `(a₀, κ₀)` with
  `0 < |a₀| < 1/2`, `P1TripLam l κ₀`;
* **`p1ts_exists_zFam`**: the glued section read through `Θ_T`, `y ↦ nodeSec_G a ζ (Θ_T y)`;
* **`p1ts_exists_aFam`**: the section of the first sphere read through `Θ_T`;
* `p1ts_fam_witness`: the parameter set `0 < |a| < 1/2`, `P1TripLam 1 κ` is nonempty.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The one-parameter families -/

section One

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- **The family `η ↦ η ∘ S_a`** near every `a₀` with `0 < |a₀| < 1/2`. -/
theorem p1ts_exists_sFam {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1tsS a y)) (U a 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := p1tsSf) (N := p1tsS) (fun _ hκ y => contMDiffAt_p1tsSf hκ y)
    (fun _ hκ y => p1tsS_eq_f hκ y) As δs h0s hmonos ha₀

/-- **The family `η ↦ η ∘ M_{c(a)} ∘ S_a`** near every `a₀` with `0 < |a₀| < 1/2`. -/
theorem p1ts_exists_msFam {a₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) :
    ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ a ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (t4kM a (p1tsS a y))) (U a 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl) isOpen_t4kΛ
    (Nf := p1tsMSf) (N := fun a => (p1tsS a).trans (t4kM a))
    (fun _ hκ y => contMDiffAt_p1tsMSf hκ y) (fun _ hκ y => p1tsMS_eq_f hκ y) As δs h0s hmonos
    ha₀

/-- **The family `η ↦ η ∘ M_{V(κ)}`** near every `κ₀` with `P1TripLam l κ₀`. -/
theorem p1ts_exists_vFam (l : ℂ) {κ₀ : ℂ} (hκ₀ : P1TripLam l κ₀) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ {κ | P1TripLam l κ} ∧
      ∃ U : ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n ℂ (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ κ ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1Mob (p1tsV1 l κ) y)) (U κ 0 v) :=
  t4r4_exists_blockFam (X := sphere3) rfl sphere3_chartsOnto (fun _ => rfl)
    (p1cet_isOpen_lam l) (Nf := fun q : ℂ × S2 => p1Mob (p1tsV1 l q.1) q.2)
    (N := fun κ => p1MAutDiffeo (p1MobAut (p1tsV1 l κ)))
    (fun _ hκ y => contMDiffAt_p1tsMobV1 hκ y) (fun _ _ _ => rfl) As δs h0s hmonos hκ₀

end One

/-! ## 2. Families in two parameters -/

section Pair

variable {X Y Z : ScBanach}

/-- **The composite of a family in `a` and a family in `κ`**, `(a, κ) ↦ V(κ) ∘ U(a)`, on
`B₁ × B₂`. -/
theorem p1ts_fam_pair {B₁ B₂ : Set ℂ} (h₁ : IsOpen B₁) (h₂ : IsOpen B₂)
    {U : ℂ → ScOperator X Y} {V : ℂ → ScOperator Y Z} (hU : ∀ n, IsScFam n ℂ X Y B₁ U)
    (hV : ∀ n, IsScFam n ℂ Y Z B₂ V) (n : ℕ) :
    IsScFam n (ℂ × ℂ) X Z (B₁ ×ˢ B₂) (fun q => (V q.2).comp (U q.1)) :=
  IsScFam.comp (h₁.prod h₂)
    ((hV n).comp_clm (ContinuousLinearMap.snd ℝ ℂ ℂ) fun _ hq => hq.2)
    ((hU n).comp_clm (ContinuousLinearMap.fst ℝ ℂ ℂ) fun _ hq => hq.1)

end Pair

section Two

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)

/-- **The family `η ↦ η ∘ Θ_T(a, κ)`**, `Θ_T(a, κ) = S_a ∘ M_{V(κ)}`, near every `(a₀, κ₀)`
with `0 < |a₀| < 1/2` and `P1TripLam l κ₀`. -/
theorem p1ts_exists_thFam (l : ℂ) {a₀ κ₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (hκ₀ : P1TripLam l κ₀) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₀, κ₀) ∈ B ∧ B ⊆ t4kΛ ×ˢ {κ | P1TripLam l κ} ∧
      ∃ U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ q ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (p1tsTh l q.1 q.2 y)) (U q 0 v) := by
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁, S, hS, hSr⟩ := p1ts_exists_sFam As δs h0s hmonos ha₀
  obtain ⟨B₂, hB₂o, hκ₀B₂, hB₂, V, hV, hVr⟩ := p1ts_exists_vFam As δs h0s hmonos l hκ₀
  refine ⟨B₁ ×ˢ B₂, hB₁o.prod hB₂o, ⟨ha₀B₁, hκ₀B₂⟩, prod_mono hB₁ hB₂,
    fun q => (V q.2).comp (S q.1), p1ts_fam_pair hB₁o hB₂o hS hV, fun q hq η v hr => ?_⟩
  have h := hVr q.2 hq.2 _ _ (hSr q.1 hq.1 η v hr)
  rw [ScOperator.comp_apply]
  exact h

/-- **The family `η ↦ η ∘ M_{c(a)} ∘ Θ_T(a, κ)`** near every `(a₀, κ₀)`. -/
theorem p1ts_exists_wFam (l : ℂ) {a₀ κ₀ : ℂ} (ha₀ : a₀ ∈ t4kΛ) (hκ₀ : P1TripLam l κ₀) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₀, κ₀) ∈ B ∧ B ⊆ t4kΛ ×ˢ {κ | P1TripLam l κ} ∧
      ∃ U : ℂ × ℂ → ScOperator (blocks As δs h0s hmonos) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks As δs h0s hmonos) (blocks As δs h0s hmonos) B U) ∧
        ∀ q ∈ B, ∀ (η : Section E sphere3) (v : (blocks As δs h0s hmonos) 0), IsRep η v →
          IsRep (A := As) (fun y => η (t4kM q.1 (p1tsTh l q.1 q.2 y))) (U q 0 v) := by
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁, S, hS, hSr⟩ := p1ts_exists_msFam As δs h0s hmonos ha₀
  obtain ⟨B₂, hB₂o, hκ₀B₂, hB₂, V, hV, hVr⟩ := p1ts_exists_vFam As δs h0s hmonos l hκ₀
  refine ⟨B₁ ×ˢ B₂, hB₁o.prod hB₂o, ⟨ha₀B₁, hκ₀B₂⟩, prod_mono hB₁ hB₂,
    fun q => (V q.2).comp (S q.1), p1ts_fam_pair hB₁o hB₂o hS hV, fun q hq η v hr => ?_⟩
  have h := hVr q.2 hq.2 _ _ (hSr q.1 hq.1 η v hr)
  rw [ScOperator.comp_apply]
  exact h

end Two

/-! ## 3. The glued section and the section of the first sphere, moved by `Θ_T` -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs)
  {c0 : E} (A : SectionAtlas (E := E) twoSpheres (fun _ => c0)) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
  (hmono : StrictMono δ)

/-- **The glued section read through `Θ_T`**: near every `(a₀, κ₀)` with `0 < |a₀| < a₁ ≤ 1/2`
and `P1TripLam l κ₀`, a family `Z(a, κ)` from the blocks of an atlas of `twoSpheres` (standard
necks, glueing charts) to the blocks of an atlas of `sphere3`, in the class `IsScFam n` for every
`n`, mapping the representatives of a continuous matching `ζ` to those of
`y ↦ nodeSec_G a ζ (Θ_T(a, κ) y)`. -/
theorem p1ts_exists_zFam (l : ℂ) (hA : IsStdNeck A) (hG : GlueCharts A) {a₁ : ℝ}
    (ha₁' : a₁ ≤ 1 / 2) {a₀ κ₀ : ℂ} (ha₀ : a₀ ≠ 0) (ha₁ : ‖a₀‖ < a₁) (hκ₀ : P1TripLam l κ₀) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₀, κ₀) ∈ B ∧
      (∀ q ∈ B, q.1 ∈ t4kΛ ∧ ‖q.1‖ < a₁ ∧ P1TripLam l q.2) ∧
      ∃ Z : ℂ × ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Z) ∧
        ∀ q ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (ζ : Section E twoSpheres), IsRep ζ v →
          Continuous ζ → IsMatchingSection twoSpheres ζ →
            IsRep (A := As) (fun y => nodeSec_G stdCutoff q.1 ζ (p1tsTh l q.1 q.2 y))
              (Z q 0 v) := by
  obtain ⟨B₁, hB₁o, ha₀B₁, hB₁, F, hF, hFr⟩ :=
    t4k_fwdFam_core As δs h0s hmonos A δ h0 hmono (t4kk_transOut hA hG) ha₀ ha₁ ha₁'
  have ha₀Λ : a₀ ∈ t4kΛ := ⟨ha₀, ha₁.trans_le ha₁'⟩
  obtain ⟨B₂, hB₂o, ha₀B₂, hB₂Λ, U, hU, hUr⟩ := p1ts_exists_wFam As δs h0s hmonos l ha₀Λ hκ₀
  set hd := sphere3_sectionsDense q' As δs h0s hmonos
  have hB₁o' : IsOpen (B₁ ×ˢ (univ : Set ℂ)) := hB₁o.prod isOpen_univ
  refine ⟨(B₁ ×ˢ univ) ∩ B₂, hB₁o'.inter hB₂o, ⟨⟨ha₀B₁, mem_univ _⟩, ha₀B₂⟩,
    fun q hq => ⟨(hB₂Λ hq.2).1, (hB₁ q.1 hq.1.1).2, (hB₂Λ hq.2).2⟩,
    fun q => (U q).comp (hd.inclOp.comp ((F q.1).comp (ScOperator.id _))), fun n => ?_,
    fun q hq v ζ hr hc hm => ?_⟩
  · have hF' : IsScFam n (ℂ × ℂ) (blocks A δ h0 hmono) (blocks As δs h0s hmonos) (B₁ ×ˢ univ)
        fun q => hd.inclOp.comp ((F q.1).comp (ScOperator.id _)) :=
      ((hF n).sandwich hd.inclOp (ScOperator.id _)).comp_clm (ContinuousLinearMap.fst ℝ ℂ ℂ)
        fun _ hq => hq.1
    exact IsScFam.comp (hB₁o'.inter hB₂o) ((hU n).mono inter_subset_right)
      (hF'.mono inter_subset_left)
  · have hx := (torusEta_spec (F q.1 0 v)).2.1
    rw [hFr q.1 hq.1.1 v ζ hr hc hm] at hx
    have hy := hUr q hq.2 _ _ hx
    have hΛ : q.1 ∈ t4kΛ := (hB₂Λ hq.2).1
    have e : (fun y => nodeSec_G stdCutoff q.1 ζ (nodeSa_mobInv (nodeSa_c q.1)
        (t4kM q.1 (p1tsTh l q.1 q.2 y)))) =
          fun y => nodeSec_G stdCutoff q.1 ζ (p1tsTh l q.1 q.2 y) := by
      funext y
      rw [t4kM_eq hΛ, nodeSa_mobInv_mob (nodeSa_c_ne_one hΛ.1 hΛ.2) (nodeSa_c_ne_I hΛ.1 hΛ.2)]
    exact p1ns_isRep_congr e hy

/-- **The section of the first sphere read through `Θ_T`**: for `φ` smooth on `S²` and
vanishing near `e₂`, near every `(a₀, κ₀)` with `0 < |a₀| < 1/2` and `P1TripLam l κ₀`, a family
`A(a, κ)` in the class `IsScFam n` for every `n`, mapping the representatives of `η` to those of
`y ↦ φ(Θ_T y) η₁(Θ_T y) + (1 - φ(Θ_T y)) η₁(e₂)`, `η₁` the restriction of `η` to the first
sphere. -/
theorem p1ts_exists_aFam (l : ℂ) (hA : IsStdNeck A) (hG : GlueCharts A)
    (φ : C^∞⟮𝓘(ℝ, E2), S2; 𝓘(ℝ), ℝ⟯) (hφ : ∀ᶠ y in 𝓝 (pt 2), φ y = 0) {a₀ κ₀ : ℂ}
    (ha₀ : a₀ ∈ t4kΛ) (hκ₀ : P1TripLam l κ₀) :
    ∃ B : Set (ℂ × ℂ), IsOpen B ∧ (a₀, κ₀) ∈ B ∧ B ⊆ t4kΛ ×ˢ {κ | P1TripLam l κ} ∧
      ∃ Ac : ℂ × ℂ → ScOperator (blocks A δ h0 hmono) (blocks As δs h0s hmonos),
        (∀ n, IsScFam n (ℂ × ℂ) (blocks A δ h0 hmono) (blocks As δs h0s hmonos) B Ac) ∧
        ∀ q ∈ B, ∀ (v : (blocks A δ h0 hmono) 0) (η : Section E twoSpheres), IsRep η v →
          IsRep (A := As) (fun y => φ (p1tsTh l q.1 q.2 y) • η (Sum.inl (p1tsTh l q.1 q.2 y)) +
            (1 - φ (p1tsTh l q.1 q.2 y)) • η (Sum.inl (pt 2))) (Ac q 0 v) := by
  obtain ⟨H, hH⟩ := t4kk_transOut_side As δs h0s hmonos A δ h0 hmono hA hG true φ hφ
  obtain ⟨B, hBo, ha₀B, hBΛ, U, hU, hUr⟩ := p1ts_exists_thFam As δs h0s hmonos l ha₀ hκ₀
  refine ⟨B, hBo, ha₀B, hBΛ, fun q => (U q).comp H, fun n => ?_, fun q hq v η hr => ?_⟩
  · exact IsScFam.comp hBo (hU n) (isScFam_const n B H)
  · have h1 := hUr q hq _ _ (hH η v hr)
    have e : (fun y => φ (p1tsTh l q.1 q.2 y) • η (t4kkι true (p1tsTh l q.1 q.2 y)) +
        (1 - φ (p1tsTh l q.1 q.2 y)) • η (t4kkι true (pt 2))) = fun y =>
          φ (p1tsTh l q.1 q.2 y) • η (Sum.inl (p1tsTh l q.1 q.2 y)) +
            (1 - φ (p1tsTh l q.1 q.2 y)) • η (Sum.inl (pt 2)) := rfl
    rw [ScOperator.comp_apply]
    exact p1ns_isRep_congr e h1

end Glue

/-! ## 4. The parameter set is nonempty -/

/-- **The parameter set of the families is nonempty**: `a = 1/4` has `0 < |a| < 1/2`, and
`P1TripLam 1 (-1)` holds. -/
theorem p1ts_fam_witness : (1 / 4 : ℂ) ∈ t4kΛ ∧ P1TripLam 1 (-1) := by
  refine ⟨⟨by norm_num, ?_⟩, ?_⟩
  · rw [norm_div, norm_one]; norm_num
  · exact p1te_lam_one (by simp [p1trcLam])

end GWMemoir

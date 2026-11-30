import GWMemoir.GwIsoMixCont

/-!
# Joint continuity of `(a, v) ↦ w(a, v)` on level `0`: the reduction to one variable

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (pp. 69–70),
for the mixed pair `(Ψ, Ψ')` at the self-node of `sphereNode` (`GWMemoir.GwIsoMixCont`).

For every `a ∈ W` the map `v ↦ w(a, v)` is a bounded linear operator on level `0`
(`gwIsoMix_wCLM`).  By the uniform boundedness principle (`banach_steinhaus`, level `0` is
complete and `ℂ` is locally compact), the joint continuity of `(a, v) ↦ w(a, v)` on
`W × H^{3,δ₀}_c` is equivalent to the continuity of `a ↦ w(a, v)` on `W` for every single `v`,
and also to the continuity of `a ↦ w(a, v)` for the `v` of a dense set together with a bound
`‖w(b, v)‖ ≤ C ‖v‖` that is uniform for `b` near each `a ∈ W`.

* `gwIsoMixA_continuousOn_of_bound`: a family of bounded linear maps with a locally uniform
  bound, continuous in the parameter for every vector, is jointly continuous.
* `gwIsoMixA_bound_of_sep`: the locally uniform bound (Banach–Steinhaus on a compact
  neighbourhood).
* `gwIsoMixA_sep_of_dense`: continuity in the parameter on a dense set of vectors and a locally
  uniform bound give it for every vector.
* **`gwIsoMixA_w_continuousOn_iff`**, **`gwIsoMixA_w_continuousOn_iff_dense`**: the two
  equivalent forms of the joint continuity of `w` on `W × H^{3,δ₀}_c`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. Families of bounded linear maps -/

section Generic

variable {Λ X Y : Type*} [TopologicalSpace Λ] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **Joint continuity from a locally uniform bound**: if `f a` is bounded linear for `a ∈ U`,
`‖f b x‖ ≤ C ‖x‖` for `b` near each `a ∈ U`, and `a ↦ f a x` is continuous on `U` for every `x`,
then `(a, x) ↦ f a x` is continuous on `U × X`. -/
theorem gwIsoMixA_continuousOn_of_bound {U : Set Λ} (hU : IsOpen U) {f : Λ → X → Y}
    (hlin : ∀ a ∈ U, ∃ T : X →L[ℝ] Y, ∀ x, T x = f a x)
    (hbd : ∀ a ∈ U, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ x, ‖f b x‖ ≤ C * ‖x‖)
    (hsep : ∀ x, ContinuousOn (fun a => f a x) U) :
    ContinuousOn (fun p : Λ × X => f p.1 p.2) (U ×ˢ univ) := by
  rintro ⟨a, x⟩ ⟨ha, -⟩
  change a ∈ U at ha
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC⟩ := hbd a ha
  have hsub : ∀ᶠ b in 𝓝 a, b ∈ U ∧ ∀ y, ‖f b y‖ ≤ C * ‖y‖ :=
    Filter.Eventually.and (hU.mem_nhds ha) hC
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have e1 : Tendsto (fun p : Λ × X => ‖p.2 - x‖) (𝓝 (a, x)) (𝓝 0) := by
    have hc : Continuous fun p : Λ × X => ‖p.2 - x‖ := by fun_prop
    simpa using hc.tendsto (a, x)
  have e2 : Tendsto (fun p : Λ × X => ‖f p.1 x - f a x‖) (𝓝 (a, x)) (𝓝 0) := by
    have hc : ContinuousAt (fun b => f b x) a := (hsep x).continuousAt (hU.mem_nhds ha)
    have hc' : ContinuousAt (fun p : Λ × X => f p.1 x) (a, x) :=
      ContinuousAt.comp_of_eq hc continuousAt_fst rfl
    simpa using (hc'.sub (continuousAt_const (y := f a x))).norm.tendsto
  have h1 : Tendsto (fun p : Λ × X => C * ‖p.2 - x‖ + ‖f p.1 x - f a x‖) (𝓝 (a, x)) (𝓝 0) := by
    simpa using (e1.const_mul C).add e2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  have hev : ∀ᶠ p : Λ × X in 𝓝 (a, x), p.1 ∈ U ∧ ∀ y, ‖f p.1 y‖ ≤ C * ‖y‖ :=
    (continuousAt_fst (p := (a, x))).eventually hsub
  filter_upwards [hev] with p hp
  obtain ⟨T, hT⟩ := hlin p.1 hp.1
  have e : f p.1 p.2 - f a x = f p.1 (p.2 - x) + (f p.1 x - f a x) := by
    rw [← hT p.2, ← hT x, ← hT (p.2 - x), map_sub]
    abel
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add_left (hp.2 _) _)

/-- **The locally uniform bound (Banach–Steinhaus)**: if `X` is complete, `Λ` locally compact,
`f a` bounded linear for `a ∈ U` and `a ↦ f a x` continuous on `U` for every `x`, then near every
`a ∈ U` the operator norms of `f b` are bounded. -/
theorem gwIsoMixA_bound_of_sep [LocallyCompactSpace Λ] [CompleteSpace X] {U : Set Λ}
    (hU : IsOpen U) {f : Λ → X → Y} (hlin : ∀ a ∈ U, ∃ T : X →L[ℝ] Y, ∀ x, T x = f a x)
    (hsep : ∀ x, ContinuousOn (fun a => f a x) U) :
    ∀ a ∈ U, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ x, ‖f b x‖ ≤ C * ‖x‖ := by
  intro a ha
  obtain ⟨K, hK, haK, hKU⟩ := exists_compact_subset hU ha
  choose! T hT using hlin
  have hpt : ∀ x, ∃ C, ∀ i : K, ‖T i x‖ ≤ C := by
    intro x
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn ((hsep x).mono hKU)
    exact ⟨C, fun i => by rw [hT i (hKU i.2)]; exact hC i i.2⟩
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun i : K => T i) hpt
  refine ⟨C, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 haK] with b hb x
  rw [← hT b (hKU hb)]
  exact ((T b).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hC ⟨b, hb⟩) (norm_nonneg _))

/-- **From a dense set of vectors to all vectors**: with a locally uniform bound, continuity of
`a ↦ f a x` on `U` for the `x` of a dense set gives it for every `x`. -/
theorem gwIsoMixA_sep_of_dense {U : Set Λ} (hU : IsOpen U) {f : Λ → X → Y}
    (hlin : ∀ a ∈ U, ∃ T : X →L[ℝ] Y, ∀ x, T x = f a x)
    (hbd : ∀ a ∈ U, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ x, ‖f b x‖ ≤ C * ‖x‖) {D : Set X}
    (hD : Dense D) (hsep : ∀ x ∈ D, ContinuousOn (fun a => f a x) U) :
    ∀ x, ContinuousOn (fun a => f a x) U := by
  intro x a ha
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨C, hC⟩ := hbd a ha
  set C' := max C 0 + 1
  have hC'0 : 0 < C' := by positivity
  have hCC' : C ≤ C' := (le_max_left C 0).trans (by linarith)
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨d, hd, hxd⟩ := hD.exists_dist_lt x (by positivity : 0 < ε / (4 * C'))
  have hcd : ContinuousAt (fun b => f b d) a := (hsep d hd).continuousAt (hU.mem_nhds ha)
  have h2 := (Metric.tendsto_nhds.1 hcd) (ε / 2) (by positivity)
  have hCa : ∀ y, ‖f a y‖ ≤ C * ‖y‖ := hC.self_of_nhds
  filter_upwards [hU.mem_nhds ha, hC, h2] with b hb hCb hb2
  obtain ⟨T, hT⟩ := hlin b hb
  obtain ⟨T₀, hT₀⟩ := hlin a ha
  have e : f b x - f a x = f b (x - d) + (f b d - f a d) + f a (d - x) := by
    rw [← hT x, ← hT d, ← hT (x - d), ← hT₀ x, ← hT₀ d, ← hT₀ (d - x), map_sub, map_sub]
    abel
  have hxd' : ‖x - d‖ < ε / (4 * C') := by rwa [← dist_eq_norm]
  have hdx : ‖d - x‖ = ‖x - d‖ := norm_sub_rev _ _
  have k1 : C * ‖x - d‖ ≤ C' * ‖x - d‖ := mul_le_mul_of_nonneg_right hCC' (norm_nonneg _)
  have k2 : C' * ‖x - d‖ < C' * (ε / (4 * C')) := mul_lt_mul_of_pos_left hxd' hC'0
  have k3 : C' * (ε / (4 * C')) = ε / 4 := by field_simp
  rw [dist_eq_norm, e]
  have hb2' : ‖f b d - f a d‖ < ε / 2 := by rwa [← dist_eq_norm]
  calc ‖f b (x - d) + (f b d - f a d) + f a (d - x)‖
      ≤ ‖f b (x - d)‖ + ‖f b d - f a d‖ + ‖f a (d - x)‖ := norm_add₃_le
    _ ≤ C * ‖x - d‖ + ‖f b d - f a d‖ + C * ‖d - x‖ := by
        have := hCb (x - d); have := hCa (d - x); linarith
    _ < ε := by rw [hdx]; linarith

end Generic

/-! ## 2. The joint continuity of `w` -/

section W

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β) {a₀ : ℂ}
  (ha0 : a₀ ≠ 0) (ha1 : ‖a₀‖ < gwIsoKP_a1 A hF)

local notation "SE" => sectionSc A δ h0 hmono hD

include hS hδ0 in
lemma gwIsoMixA_w_lin :
    ∀ a ∈ gwIsoPa_W a₀, ∃ T : SE 0 →L[ℝ] SE 0,
      ∀ v, T v = gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v) :=
  fun _ hW => ⟨gwIsoMix_wCLM S j hD hS hF hδ0 hβ ha0 ha1 hW,
    gwIsoMix_wCLM_apply S j hD hS hF hδ0 hβ ha0 ha1 hW⟩

include hS hδ0 in
/-- **Joint continuity of `w` on `W × H^{3,δ₀}_c` is continuity in `a` for every `v`.** -/
theorem gwIsoMixA_w_continuousOn_iff :
    ContinuousOn (gwIsoPb_w S j hD hF hβ ha0 ha1) (gwIsoPa_W a₀ ×ˢ univ) ↔
      ∀ v : SE 0, ContinuousOn (fun a => gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v))
        (gwIsoPa_W a₀) := by
  constructor
  · intro h v
    exact h.comp (continuousOn_id.prodMk continuousOn_const) fun a ha => ⟨ha, mem_univ _⟩
  · intro h
    have hlin := gwIsoMixA_w_lin S j hD hS hF hδ0 hβ ha0 ha1
    exact gwIsoMixA_continuousOn_of_bound (f := fun a v => gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v))
      (gwIsoPa_isOpen_W a₀) hlin
      (gwIsoMixA_bound_of_sep (gwIsoPa_isOpen_W a₀) hlin h) h

include hS hδ0 in
/-- **Joint continuity of `w` on `W × H^{3,δ₀}_c` is continuity in `a` on a dense set of `v`
together with a locally uniform bound `‖w(b, v)‖ ≤ C ‖v‖`.** -/
theorem gwIsoMixA_w_continuousOn_iff_dense :
    ContinuousOn (gwIsoPb_w S j hD hF hβ ha0 ha1) (gwIsoPa_W a₀ ×ˢ univ) ↔
      (∀ a ∈ gwIsoPa_W a₀, ∃ C : ℝ, ∀ᶠ b in 𝓝 a, ∀ v : SE 0,
          ‖gwIsoPb_w S j hD hF hβ ha0 ha1 (b, v)‖ ≤ C * ‖v‖) ∧
        ∃ D : Set (SE 0), Dense D ∧ ∀ v ∈ D,
          ContinuousOn (fun a => gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v)) (gwIsoPa_W a₀) := by
  have hlin := gwIsoMixA_w_lin S j hD hS hF hδ0 hβ ha0 ha1
  rw [gwIsoMixA_w_continuousOn_iff S j hD hS hF hδ0 hβ ha0 ha1]
  constructor
  · intro h
    exact ⟨gwIsoMixA_bound_of_sep (gwIsoPa_isOpen_W a₀) hlin h, univ, dense_univ,
      fun v _ => h v⟩
  · rintro ⟨hb, D, hD', h⟩
    exact gwIsoMixA_sep_of_dense (f := fun a v => gwIsoPb_w S j hD hF hβ ha0 ha1 (a, v))
      (gwIsoPa_isOpen_W a₀) hlin hb hD' h

end W

end GWMemoir

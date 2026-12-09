import GWMemoir.Torus4GlobT2
import GWMemoir.GwIsoPairPropSelf

/-!
# Theorem 3.22 on `Z_{0,4}(T^{2n})` from the chart maps and properness near the nodal points

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.22, read against
the 2021 book, Definition 19.4.1 (v1) (p. 879), for the family of `GWMemoir.Torus4Glob`.

(v1) is checked through the sequence condition `gwIsoPr_SeqV1` (`gwIsoPr_propernessV1_of_seq`):
for every chart `Ψ` and `o ∈ O` there is an open `U ∋ o` such that every sequence in `M(Ψ, Ψ')`
with sources in `U` and convergent targets has a subsequence whose sources converge to the source
of an element of `M(Ψ, Ψ')`.

**The ends of the nodal charts.**  The fourth marked point of the smooth normal form of `S_a`
tends, as `a → 0`, to `0` for `12 | 34` (`λ(a) = κ(c(a)) → 0`, `t4gLam_tendsto_zero`), and to `∞`
and `1` for `13 | 24` and `14 | 23` (the relabelled normal forms are `S(1/λ)` and `S(1 - λ)`).
`T4gEnd` records this for a chart map; `T4gNodeChartE` is a chart map with its end
(`t4g_nodeChartE_zero` for `12 | 34` from `T4gNodeSmSc`).

**What is proved.**  Given the chart maps with their ends, (v1) holds

* at every point of the smooth chart, with `U` the points whose cross-ratio lies in a compact
  neighbourhood in `ℂ \ {0, 1}`: a sequence of nodal points with convergent images in the smooth
  chart cannot go to `a = 0`;
* at every point `a ≠ 0` of a nodal chart, with `U = τ⁻¹(N)`, `N` a neighbourhood of `τ(o)` with
  closure in `τ(V)` and with cross-ratios in a compact set;
* at the points `a = 0` of a nodal chart for the pairs with the charts of the other splittings:
  their transition sets lie over `a ≠ 0`, the two ends are different, and the limit is reached
  through the smooth chart.

The remaining part of (v1), at the points `a = 0` of a nodal chart for the smooth chart and the
charts of the same splitting, is `T4gNodeProperZero` (the continuity of the inverse of the gluing
map near the nodal domain).  **`t4g_theorem_3_22_of_charts`** gives Theorem 3.22 for every
transition data, and **`memoir_polyfold_structure_torus4_glob_proper`** the polyfold structure
on `Z` with no Theorem 3.22 among the hypotheses.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The ends `0`, `∞`, `1` of `ℂ \ {0, 1}` -/

section Ends

/-- **The ends of the three splittings**: `0` for `12 | 34`, `∞` for `13 | 24`, `1` for
`14 | 23`. -/
def t4gEndF : Fin 3 → Filter ℂ := ![𝓝 0, cocompact ℂ, 𝓝 1]

/-- Disjoint neighbourhoods of the three ends. -/
def t4gB : Fin 3 → Set ℂ := ![Metric.ball 0 (1 / 3), {z | 2 < ‖z‖}, Metric.ball 1 (1 / 3)]

lemma t4gB_mem (s : Fin 3) : t4gB s ∈ t4gEndF s := by
  fin_cases s
  · exact Metric.ball_mem_nhds _ (by norm_num)
  · have h : {z : ℂ | 2 < ‖z‖} = (Metric.closedBall 0 2)ᶜ := by
      ext z; simp [not_le]
    change {z : ℂ | 2 < ‖z‖} ∈ cocompact ℂ
    rw [h]
    exact (isCompact_closedBall 0 2).compl_mem_cocompact
  · exact Metric.ball_mem_nhds _ (by norm_num)

lemma t4gB_disjoint {s s' : Fin 3} (hss : s ≠ s') {z : ℂ} (h : z ∈ t4gB s) (h' : z ∈ t4gB s') :
    False := by
  have k01 : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) (1 / 3) → z ∈ Metric.ball (1 : ℂ) (1 / 3) → False :=
    fun z h0 h1 => by
      rw [Metric.mem_ball, dist_zero_right] at h0
      rw [Metric.mem_ball, dist_eq_norm] at h1
      have := norm_sub_le_norm_sub_add_norm_sub (1 : ℂ) z 0
      rw [sub_zero, norm_one, norm_sub_rev, sub_zero] at this
      linarith
  have k0i : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) (1 / 3) → 2 < ‖z‖ → False := fun z h0 h1 => by
    rw [Metric.mem_ball, dist_zero_right] at h0
    linarith
  have k1i : ∀ z : ℂ, z ∈ Metric.ball (1 : ℂ) (1 / 3) → 2 < ‖z‖ → False := fun z h0 h1 => by
    rw [Metric.mem_ball, dist_eq_norm] at h0
    have := norm_le_norm_add_norm_sub' z 1
    rw [norm_one] at this
    linarith
  fin_cases s <;> fin_cases s' <;> simp only [t4gB] at h h' <;> first
    | exact hss rfl
    | exact k01 z h h'
    | exact k01 z h' h
    | exact k0i z h h'
    | exact k0i z h' h
    | exact k1i z h h'
    | exact k1i z h' h

/-- **A compact subset of `ℂ \ {0, 1}` stays away from every end.** -/
lemma t4g_compl_mem_end (s : Fin 3) {K : Set torus4ΛStd} (hK : IsCompact K) :
    (Subtype.val '' K)ᶜ ∈ t4gEndF s := by
  have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
  have h0 : (0 : ℂ) ∉ Subtype.val '' K := fun ⟨κ, _, e⟩ => (torus4ΛStd_spec κ.1 κ.2).1 e
  have h1 : (1 : ℂ) ∉ Subtype.val '' K := fun ⟨κ, _, e⟩ => (torus4ΛStd_spec κ.1 κ.2).2 e
  fin_cases s
  · exact hK'.isClosed.isOpen_compl.mem_nhds h0
  · exact hK'.compl_mem_cocompact
  · exact hK'.isClosed.isOpen_compl.mem_nhds h1

/-- A compact neighbourhood of a point of `ℂ \ {0, 1}`. -/
lemma t4g_exists_compact_nhds (κ : torus4ΛStd) :
    ∃ K : Set torus4ΛStd, IsCompact K ∧ κ ∈ interior K := by
  have : LocallyCompactSpace torus4ΛStd := torus4ΛStd.isOpen.locallyCompactSpace
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds κ
  exact ⟨K, hK, mem_interior_iff_mem_nhds.2 hKn⟩

/-- **`λ(a) → 0` as `a → 0`**: `κ(c(a))` with `c` continuous, `c(0) = 0`, `κ(0) = 0`. -/
theorem t4gLam_tendsto_zero {B : Set ℂ} (hB : B ∈ 𝓝 (0 : ℂ)) :
    ∃ ε > 0, ∀ a : ℂ, a ≠ 0 → ‖a‖ < ε → t4gLam a ∈ B := by
  have hκ : ContinuousAt nodeSa_kappa 0 := by
    unfold nodeSa_kappa
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    norm_num
  have hf : ContinuousAt (fun a => nodeSa_kappa (nodeDef212_cc a)) 0 := by
    refine ContinuousAt.comp (g := nodeSa_kappa) (f := nodeDef212_cc) (x := (0 : ℂ)) ?_
      nodeDef212_continuous_cc.continuousAt
    rw [nodeDef212_cc_zero]
    exact hκ
  have hf0 : nodeSa_kappa (nodeDef212_cc 0) = 0 := by
    rw [nodeDef212_cc_zero, nodeSa_kappa]; simp
  have hpre : (fun a => nodeSa_kappa (nodeDef212_cc a)) ⁻¹' B ∈ 𝓝 (0 : ℂ) := by
    refine hf.preimage_mem_nhds ?_
    rw [hf0]
    exact hB
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hpre
  refine ⟨ε, hε, fun a ha0 ha => ?_⟩
  have hm := hball (show a ∈ Metric.ball 0 ε by rwa [Metric.mem_ball, dist_zero_right])
  simp only [mem_preimage, nodeDef212_cc_of_ne ha0] at hm
  exact hm

end Ends

/-! ## 2. Chart maps with ends and properness near the nodal points -/

section Hyp

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c

/-- The cross-ratio coordinate `κ` of a point of the smooth chart. -/
def t4gK (z : (PS).O) : ℂ := ((z.1 : torus4ΛStd) : ℂ)

lemma continuous_t4gK : Continuous (t4gK L hsq hskew As δs h0s hmonos c) :=
  continuous_subtype_val.comp continuous_fst

/-- The gluing parameter `a` of a point of the nodal chart `(s, j)`. -/
def t4gA (s : Fin 3) (j : Fin N) (p : (PN s j).O) : ℂ := p.down.1.1

lemma continuous_t4gA (s : Fin 3) (j : Fin N) :
    Continuous (t4gA L hsq hskew As δs h0s hmonos c s j) :=
  continuous_fst.comp (continuous_subtype_val.comp continuous_uliftDown)

/-- **The end of a chart map of the nodal chart `(s, j)`**: as `a → 0`, the cross-ratio
coordinate of `τ(p)` tends to the end `t4gEndF s`. -/
def T4gEnd (s : Fin 3) (j : Fin N) (τ : (PN s j).O → (PS).O) : Prop :=
  ∀ B ∈ t4gEndF s, ∃ ε > 0, ∀ p ∈ t4gVs L hsq hskew As δs h0s hmonos c s j,
    ‖p.down.1.1‖ < ε → t4gK L hsq hskew As δs h0s hmonos c (τ p) ∈ B

/-- **A chart map of the nodal chart `(s, j)` into the smooth chart over `a ≠ 0`, with its
end.** -/
def T4gNodeChartE (s : Fin 3) (j : Fin N) : Prop :=
  ∃ (τ : (PN s j).O → (PS).O) (g : (PS).O → (PN s j).O),
    T4gChartTo (PN s j) (PS) (t4gVs L hsq hskew As δs h0s hmonos c s j) τ g ∧
      T4gEnd L hsq hskew As δs h0s hmonos c s j τ

/-- **Properness near the nodal points of the chart `(s, j)`**: every point over `a = 0` has an
open neighbourhood `U` on which the sequence condition of (v1) holds for the smooth chart and for
the nodal charts of the same splitting. -/
def T4gNodeProperZero (s : Fin 3) (j : Fin N) : Prop :=
  ∀ o : (PN s j).O, o.down.1.1 = 0 → ∃ U : Set (PN s j).O, IsOpen U ∧ o ∈ U ∧
    gwIsoPr_SeqV1 (PN s j) (PS) U ∧ ∀ j', gwIsoPr_SeqV1 (PN s j) (PN s j') U

variable {L hsq hskew As δs h0s hmonos c}

lemma T4gNodeChartE.chart {s : Fin 3} {j : Fin N}
    (H : T4gNodeChartE L hsq hskew As δs h0s hmonos c s j) :
    T4gNodeChart L hsq hskew As δs h0s hmonos c s j := by
  obtain ⟨τ, g, Hc, -⟩ := H
  exact ⟨τ, g, Hc⟩

/-- **The chart map of `12 | 34` from `T4gNodeSmSc`, with its end `0`.** -/
theorem t4g_nodeChartE_zero {j : Fin N} (H : T4gNodeSmSc L hsq As δs h0s hmonos c j) :
    T4gNodeChartE L hsq hskew As δs h0s hmonos c 0 j := by
  obtain ⟨ξ, g, hξ, hd⟩ := H
  obtain ⟨τ', g', Hc⟩ := t4g_nodeChart_zero (hskew := hskew) ⟨ξ, g, hξ, hd⟩
  refine ⟨t4gTau L hsq As δs h0s hmonos c j ξ, g, ?_, ?_⟩
  · refine ⟨hd, fun q hq => ?_, fun q z f => ?_⟩
    · have e := t4g_obj_tau (hskew := hskew) hξ q hq
      exact ⟨by rw [← e]; exact StableMap.Iso.refl _⟩
    · obtain ⟨f⟩ := f
      exact t4g_ne_zero_of_iso_sm f
  · intro B hB
    obtain ⟨ε, hε, hε'⟩ := t4gLam_tendsto_zero (B := B) hB
    refine ⟨ε, hε, fun p hp hpε => ?_⟩
    have hp' : p.down.1.1 ≠ 0 := hp
    have e : t4gTau L hsq As δs h0s hmonos c j ξ p =
        (⟨t4gLam p.down.1.1, t4gLam_mem hp' (saQCore_half p.down)⟩,
          ULift.up (QuotientAddGroup.mk (ξ p.down))) := by
      unfold t4gTau
      rw [dif_neg hp']
    unfold t4gK
    rw [e]
    exact hε' _ hp' hpε

end Hyp

/-! ## 3. The sequence condition -/

section Seq

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w)}
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0}
  {hmonos : StrictMono δs} {N : ℕ} {c : Fin N → T4gNode L}

local notation "PN" => t4gPN L hsq hskew As δs h0s hmonos c
local notation "PS" => t4gPS L hsq hskew As δs h0s hmonos c
local notation "KK" => t4gK L hsq hskew As δs h0s hmonos c
local notation "VV" => t4gVs L hsq hskew As δs h0s hmonos c

variable {τ : ∀ s j, (t4gPN L hsq hskew As δs h0s hmonos c s j).O →
    (t4gPS L hsq hskew As δs h0s hmonos c).O}
  {g : ∀ s j, (t4gPS L hsq hskew As δs h0s hmonos c).O →
    (t4gPN L hsq hskew As δs h0s hmonos c s j).O}
  (Hc : ∀ s j, T4gChartTo (t4gPN L hsq hskew As δs h0s hmonos c s j)
    (t4gPS L hsq hskew As δs h0s hmonos c) (t4gVs L hsq hskew As δs h0s hmonos c s j)
    (τ s j) (g s j))
  (He : ∀ s j, T4gEnd L hsq hskew As δs h0s hmonos c s j (τ s j))

include He in
/-- **A sequence of nodal points converging to `a = 0` has cross-ratios tending to the end.** -/
theorem t4g_end_eventually {s : Fin 3} {j : Fin N} {p : ℕ → (PN s j).O} {p₀ : (PN s j).O}
    (hV : ∀ k, p k ∈ VV s j) (hp : Tendsto p atTop (𝓝 p₀)) (h0 : p₀.down.1.1 = 0) {B : Set ℂ}
    (hB : B ∈ t4gEndF s) : ∀ᶠ k in atTop, KK (τ s j (p k)) ∈ B := by
  obtain ⟨ε, hε, hε'⟩ := He s j B hB
  have ha : Tendsto (fun k => (p k).down.1.1) atTop (𝓝 0) := by
    have := ((continuous_t4gA L hsq hskew As δs h0s hmonos c s j).tendsto p₀).comp hp
    rw [t4gA, h0] at this
    exact this
  have hev := (Metric.tendsto_nhds.1 ha) ε hε
  filter_upwards [hev] with k hk
  rw [dist_zero_right] at hk
  exact hε' _ (hV k) hk

/-- A neighbourhood of a point of the smooth chart with closure inside an open set. -/
lemma t4g_exists_closure_sub {z : (PS).O} {W : Set (PS).O} (hW : IsOpen W) (hz : z ∈ W) :
    ∃ Nb : Set (PS).O, IsOpen Nb ∧ z ∈ Nb ∧ closure Nb ⊆ W := by
  have := (PS).P.metrizableSpace
  obtain ⟨C, ⟨hC, hCc⟩, hCW⟩ := (closed_nhds_basis z).mem_iff.1 (hW.mem_nhds hz)
  refine ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.2 hC, ?_⟩
  exact (closure_minimal interior_subset hCc).trans hCW

include Hc He in
/-- **(v1) at the points of the smooth chart.** -/
theorem t4g_seq_sm (z₀ : (PS).O) : ∃ U : Set (PS).O, IsOpen U ∧ z₀ ∈ U ∧
    ∀ i', gwIsoPr_SeqV1 (PS) (t4gZPsi L hsq hskew As δs h0s hmonos c i') U := by
  obtain ⟨K, hK, hκK⟩ := t4g_exists_compact_nhds z₀.1
  refine ⟨{z | z.1 ∈ interior K}, isOpen_interior.preimage continuous_fst, hκK, fun i' => ?_⟩
  rcases i' with _ | ⟨s, j⟩
  · exact (gwIsoPr_seqV1_self _).mono (subset_univ _)
  · intro e he p hp
    have hk : ∀ k, (e k).tgt ∈ VV s j ∧ (e k).src = τ s j (e k).tgt := fun k => by
      obtain ⟨f⟩ := t4g_iso_of_trans (e k)
      exact (Hc s j).eq_tau f.symm
    by_cases hpV : p ∈ VV s j
    · obtain ⟨f⟩ := (Hc s j).iso p hpV
      refine ⟨id, strictMono_id, t4gTr (τ s j p) p f.symm, ?_⟩
      have hcont := ((Hc s j).continuousOn.continuousAt
        (((Hc s j).isOpen).mem_nhds hpV)).tendsto.comp hp
      refine hcont.congr fun k => ?_
      exact (hk k).2.symm
    · exfalso
      have h0 : p.down.1.1 = 0 := not_not.1 hpV
      have hev := t4g_end_eventually He (fun k => (hk k).1) hp h0 (t4g_compl_mem_end s hK)
      obtain ⟨k, hk'⟩ := hev.exists
      apply hk'
      rw [← (hk k).2]
      exact ⟨_, interior_subset (he k), rfl⟩

include Hc He in
/-- **(v1) at the points `a ≠ 0` of a nodal chart.** -/
theorem t4g_seq_node_ne {s : Fin 3} {j : Fin N} (o : (PN s j).O) (ho : o ∈ VV s j) :
    ∃ U : Set (PN s j).O, IsOpen U ∧ o ∈ U ∧
      ∀ i', gwIsoPr_SeqV1 (PN s j) (t4gZPsi L hsq hskew As δs h0s hmonos c i') U := by
  obtain ⟨K, hK, hκK⟩ := t4g_exists_compact_nhds (τ s j o).1
  set W := τ s j '' VV s j ∩ {z | z.1 ∈ interior K}
  have hWo : IsOpen W := (Hc s j).isOpen_image.inter (isOpen_interior.preimage continuous_fst)
  obtain ⟨Nb, hNo, hzN, hNW⟩ := t4g_exists_closure_sub hWo ⟨⟨o, ho, rfl⟩, hκK⟩
  refine ⟨VV s j ∩ τ s j ⁻¹' Nb,
    (Hc s j).continuousOn.isOpen_inter_preimage (Hc s j).isOpen hNo, ⟨ho, hzN⟩, fun i' => ?_⟩
  -- the limit of `τ(p_k)`, `p_k ∈ U`, lies in `τ(V)`, and `p_k = g(τ(p_k))` converge
  have hlim : ∀ (e : ℕ → (PN s j).O) (z : (PS).O), (∀ k, e k ∈ VV s j ∩ τ s j ⁻¹' Nb) →
      Tendsto (fun k => τ s j (e k)) atTop (𝓝 z) →
      z ∈ τ s j '' VV s j ∧ Tendsto e atTop (𝓝 (g s j z)) := fun e z he hz => by
    have hzc : z ∈ closure Nb := mem_closure_of_tendsto hz (Eventually.of_forall fun k => (he k).2)
    have hzV := (hNW hzc).1
    refine ⟨hzV, ?_⟩
    have hg := ((Hc s j).continuousOn_inv.continuousAt
      ((Hc s j).isOpen_image.mem_nhds hzV)).tendsto.comp hz
    refine hg.congr fun k => ?_
    exact (Hc s j).diffeo.left_inv _ (he k).1
  rcases i' with _ | ⟨s', j'⟩
  · intro e he z hz
    have hk : ∀ k, (e k).tgt = τ s j (e k).src := fun k => by
      obtain ⟨f⟩ := t4g_iso_of_trans (e k)
      exact ((Hc s j).eq_tau f).2
    have hz' : Tendsto (fun k => τ s j (e k).src) atTop (𝓝 z) :=
      hz.congr fun k => hk k
    obtain ⟨hzV, hconv⟩ := hlim (fun k => (e k).src) z he hz'
    obtain ⟨f⟩ := (Hc s j).iso_inv hzV
    exact ⟨id, strictMono_id, t4gTr (g s j z) z f, hconv⟩
  · by_cases hii : (some (s, j) : Option (Fin 3 × Fin N)) = some (s', j')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hii)
      exact (gwIsoPr_seqV1_self _).mono (subset_univ _)
    · intro e he p' hp'
      have hk : ∀ k, (e k).tgt ∈ VV s' j' ∧ τ s j (e k).src = τ s' j' (e k).tgt := fun k => by
        obtain ⟨f⟩ := t4g_iso_of_trans (e k)
        obtain ⟨f₁⟩ := (Hc s j).iso _ (he k).1
        obtain ⟨h1, h2⟩ := (Hc s' j').eq_tau (f.symm.trans f₁)
        exact ⟨h1, h2⟩
      by_cases hpV : p' ∈ VV s' j'
      · have hz : Tendsto (fun k => τ s j (e k).src) atTop (𝓝 (τ s' j' p')) := by
          have := ((Hc s' j').continuousOn.continuousAt
            ((Hc s' j').isOpen.mem_nhds hpV)).tendsto.comp hp'
          exact this.congr fun k => (hk k).2.symm
        obtain ⟨hzV, hconv⟩ := hlim (fun k => (e k).src) _ he hz
        obtain ⟨f₁⟩ := (Hc s j).iso_inv hzV
        obtain ⟨f₂⟩ := (Hc s' j').iso p' hpV
        exact ⟨id, strictMono_id, t4gTr (g s j (τ s' j' p')) p' (f₁.trans f₂.symm), hconv⟩
      · exfalso
        have h0 : p'.down.1.1 = 0 := not_not.1 hpV
        have hev := t4g_end_eventually He (fun k => (hk k).1) hp' h0 (t4g_compl_mem_end s' hK)
        obtain ⟨k, hk'⟩ := hev.exists
        apply hk'
        rw [← (hk k).2]
        exact ⟨_, interior_subset (hNW (subset_closure (he k).2)).2, rfl⟩

include Hc He in
/-- **(v1) at the points `a = 0` of a nodal chart**, from properness near the nodal points for
the smooth chart and the charts of the same splitting; for the charts of the other splittings it
is proved. -/
theorem t4g_seq_node_zero {s : Fin 3} {j : Fin N}
    (P : T4gNodeProperZero L hsq hskew As δs h0s hmonos c s j) (o : (PN s j).O)
    (ho : o.down.1.1 = 0) :
    ∃ U : Set (PN s j).O, IsOpen U ∧ o ∈ U ∧
      ∀ i', gwIsoPr_SeqV1 (PN s j) (t4gZPsi L hsq hskew As δs h0s hmonos c i') U := by
  obtain ⟨U₂, hU₂, hoU₂, hSm, hSame⟩ := P o ho
  obtain ⟨ε, hε, hε'⟩ := He s j (t4gB s) (t4gB_mem s)
  have hUo : IsOpen (U₂ ∩ {p | ‖p.down.1.1‖ < ε}) :=
    hU₂.inter (isOpen_lt
      (continuous_norm.comp (continuous_t4gA L hsq hskew As δs h0s hmonos c s j))
      continuous_const)
  refine ⟨U₂ ∩ {p | ‖p.down.1.1‖ < ε}, hUo, ⟨hoU₂, by simp [ho, hε]⟩, fun i' => ?_⟩
  rcases i' with _ | ⟨s', j'⟩
  · exact hSm.mono inter_subset_left
  · by_cases hss : s = s'
    · subst hss
      exact (hSame j').mono inter_subset_left
    · intro e he p' hp'
      have hk : ∀ k, (e k).src ∈ VV s j ∧ (e k).tgt ∈ VV s' j' ∧
          τ s j (e k).src = τ s' j' (e k).tgt := fun k => by
        obtain ⟨f⟩ := t4g_iso_of_trans (e k)
        have hne := t4g_ne_zero_of_iso_nn hss f
        obtain ⟨f₁⟩ := (Hc s j).iso _ hne.1
        exact ⟨hne.1, hne.2, ((Hc s' j').eq_tau (f.symm.trans f₁)).2⟩
      by_cases hpV : p' ∈ VV s' j'
      · -- through the smooth chart: the sources converge by properness for `(Ψ_{s,j}, Ψ_sm)`
        have hz : Tendsto (fun k => τ s j (e k).src) atTop (𝓝 (τ s' j' p')) := by
          have := ((Hc s' j').continuousOn.continuousAt
            ((Hc s' j').isOpen.mem_nhds hpV)).tendsto.comp hp'
          exact this.congr fun k => (hk k).2.2.symm
        let e' : ℕ → (PN s j).Trans (PS) := fun k =>
          t4gTr (e k).src (τ s j (e k).src) ((Hc s j).iso _ (hk k).1).some
        obtain ⟨φ, hφ, m, hm⟩ := hSm e' (fun k => (he k).1) _ hz
        obtain ⟨fm⟩ := t4g_iso_of_trans m
        obtain ⟨hmV, hmt⟩ := (Hc s j).eq_tau fm
        have h1 : Tendsto (fun k => τ s j (e (φ k)).src) atTop (𝓝 (τ s j m.src)) :=
          ((Hc s j).continuousOn.continuousAt
            ((Hc s j).isOpen.mem_nhds hmV)).tendsto.comp hm
        have h2 : Tendsto (fun k => τ s j (e (φ k)).src) atTop (𝓝 (τ s' j' p')) :=
          hz.comp hφ.tendsto_atTop
        have heq := tendsto_nhds_unique h1 h2
        obtain ⟨f₁⟩ := (Hc s j).iso _ hmV
        obtain ⟨f₂⟩ := (Hc s' j').iso p' hpV
        rw [heq] at f₁
        exact ⟨φ, hφ, t4gTr m.src p' (f₁.trans f₂.symm), hm⟩
      · -- the two ends are different
        exfalso
        have h0 : p'.down.1.1 = 0 := not_not.1 hpV
        have hev := t4g_end_eventually He (fun k => (hk k).2.1) hp' h0 (t4gB_mem s')
        obtain ⟨k, hk'⟩ := hev.exists
        have hs := hε' _ (hk k).1 (he k).2
        rw [(hk k).2.2] at hs
        exact t4gB_disjoint hss hs hk'

end Seq

/-! ## 4. Theorem 3.22 and the polyfold structure -/

section Thm

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q'] [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'}
  (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0)
  (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)

variable {L hsq hskew As δs h0s hmonos c}

/-- **Memoir Theorem 3.22 on `Z_{0,4}(T^{2n})`**, for every transition data, from the chart maps
of the nodal charts into the smooth chart with their ends and properness near the nodal
points. -/
theorem t4g_theorem_3_22_of_charts
    (H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos c s j)
    (P : ∀ s j, T4gNodeProperZero L hsq hskew As δs h0s hmonos c s j)
    (T : (t4gZUC L hsq hskew As δs h0s hmonos c).TransitionData) :
    Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) T := by
  choose τ g Hc He using H
  have key : ∀ i (o : (t4gZPsi L hsq hskew As δs h0s hmonos c i).O),
      ∃ U : Set (t4gZPsi L hsq hskew As δs h0s hmonos c i).O, IsOpen U ∧ o ∈ U ∧
        ∀ i', gwIsoPr_SeqV1 (t4gZPsi L hsq hskew As δs h0s hmonos c i)
          (t4gZPsi L hsq hskew As δs h0s hmonos c i') U := by
    intro i o
    rcases i with _ | ⟨s, j⟩
    · exact t4g_seq_sm Hc He o
    · by_cases ho : o ∈ t4gVs L hsq hskew As δs h0s hmonos c s j
      · exact t4g_seq_node_ne Hc He o ho
      · exact t4g_seq_node_zero Hc He (P s j) o (not_not.1 ho)
  refine gwIsoPr_propernessV1_of_seq (basicOf _ T) fun Ψ o => ?_
  obtain ⟨Ψ, α, i, rfl, -⟩ := Ψ
  obtain ⟨U, hU, hoU, hs⟩ := key i o
  refine ⟨U, hU, hoU, fun Ψ' => ?_⟩
  obtain ⟨Ψ', α', i', rfl, -⟩ := Ψ'
  exact hs i'

/-- **The polyfold structure on `Z_{0,4}(T^{2n})` in class `0`, with Theorem 3.22 proved**
(memoir Theorem 1.6 through `memoir_polyfold_structure`): given the chart maps of the nodal
charts into the smooth chart over `a ≠ 0` with their ends, the transitions between nodal charts
of the same splitting over `a = 0`, and properness near the nodal points, `Z` is metrizable, with
(ZHOU), effective, with its polyfold class.  For `12 | 34` the chart map is `T4gNodeSmSc`. -/
theorem memoir_polyfold_structure_torus4_glob_proper
    (H : ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos c s j)
    (HS : ∀ s j j', j ≠ j' → T4gSameZero L hsq hskew As δs h0s hmonos c s j j')
    (P : ∀ s j, T4gNodeProperZero L hsq hskew As δs h0s hmonos c s j) :
    ∃ (hm : @MetrizableSpace (t4gZCat L hsq hskew As δs h0s hmonos c).OrbitSpace
        ((basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts (fun s j => (H s j).chart) HS)) t4g_csClosed t4g_pointFinite)).natTop
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c))),
      (basicOf _ (gwTransitionData (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
        (t4g_hL_of_charts (fun s j => (H s j).chart) HS)) t4g_csClosed t4g_pointFinite)).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ (gwTransitionData
        (t4g_theorem_3_13 (t4g_hG L hsq hskew As δs h0s hmonos c)
          (t4g_hL_of_charts (fun s j => (H s j).chart) HS))
          t4g_csClosed t4g_pointFinite)).toGCTOfMetrizable
          (t4gZ_hasClassUniformizers L hsq hskew As δs h0s hmonos c)
            hm).toGroupoidStr.OrbitSpace) :=
  memoir_polyfold_structure_torus4_glob_charts (fun s j => (H s j).chart) HS
    (t4g_theorem_3_22_of_charts H P _)

/-- The chart maps with ends for all three splittings, from `T4gNodeSmSc` for `12 | 34`. -/
theorem t4g_nodeChartE_all (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos c j)
    (H12 : ∀ s j, s ≠ 0 → T4gNodeChartE L hsq hskew As δs h0s hmonos c s j) :
    ∀ s j, T4gNodeChartE L hsq hskew As δs h0s hmonos c s j := fun s j => by
  by_cases hs : s = 0
  · subst hs
    exact t4g_nodeChartE_zero (H0 j)
  · exact H12 s j hs

end Thm

end GWMemoir

import GWMemoir.General.StructureCharts
import GWMemoir.General.GluedMapLimits

/-!
# Isomorphisms between glued surfaces with maps: limits (Memoir Lemma 3.4)

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.4, Propositions 3.3 and
3.5, the proof of Theorem 3.22 (pp. 80–83) and Appendix 5.2.

* **`ConvergentFamily l 𝒟 Q`**: glued surfaces `(S_{c_n}, k_n)` with maps `U_n : S_{c_n} → Q`,
  which converge to `(S_c, k, u)` along the filter `l`: `c_n → c`, `k_n → k` in the `C^∞`-topology,
  `U_n → u` in `C⁰`; the limit satisfies the stability condition by components.  The parameter `c` is
  arbitrary: nodal pairs may be glued in the limit, too.
* **`IsoConv`**: the convergence `f_n → f₀` of maps `f_n : S_{c_n} → S'_{c'_n}`: locally uniform convergence
  away from the nodes, read in `S` and `S'` through lifts, and necks are mapped into necks.

## Main results

* **`ConvergentFamily.exists_limit`**: Lemma 3.4 along an ultrafilter: isomorphisms
  `φ_n : S_{c_n} → S'_{c'_n}` with `U'_n ∘ φ_n = U_n` converge to an isomorphism `φ₀ : S_c → S'_{c'}`
  with `u' ∘ φ₀ = u`.
* **`core_gluedMap`**, **`neck_gluedMap`**: the glued maps `⊕_{c_n} f_n` converge to `⊕_c f` in this sense, if
  `f_n → f` locally uniformly.
* `IsoConv.unique`, `IsoConv.lim`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {ι : Type} {l : Filter ι} {𝒰 : Ultrafilter ι} {m : ℕ} {X X' : NodalSurface m}
  {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure X'} {Q : Type} [TopologicalSpace Q]

/-! ## 1. The half neck coordinates and the necks -/

section Necks

variable {c : PlumbingPar X} {x : nodalPts X} {t : 𝒟.Glued c} {ρ : ℝ}

lemma mem_neck_of_halfChart (ht : t ∈ (𝒟.halfChart c x).source) (h1 : ‖𝒟.halfChart c x t‖ < 2 * ρ)
    (h2 : ‖4 * c.at' x / 𝒟.halfChart c x t‖ < 2 * ρ) : t ∈ 𝒟.neck c x ρ := by
  rw [mem_halfChart_source] at ht
  rw [halfChart_apply] at h1 h2
  obtain ⟨p, hp, hpx, rfl, he⟩ := exists_lift_of_mem ht.1
  rw [he] at h1 h2
  rw [norm_mul] at h1
  have h1' : ‖𝒟.chart x p‖ < ρ := by norm_num at h1; linarith
  have h2' : ‖c.at' x / 𝒟.chart x p‖ < ρ := by
    rw [mul_div_mul_comm, norm_mul] at h2
    norm_num at h2 ⊢; linarith
  intro q hq
  rw [lifts_proj hp] at hq
  rcases hq with rfl | ⟨y, hr⟩
  · exact Or.inl ⟨hpx.1, h1'.le⟩
  · have hy : x = y := eq_of_mem (disk_subset_cdisk _ _ hpx) (disk_subset_cdisk _ _ hr.2.1)
    subst hy
    refine Or.inr ⟨hr.2.2.1.1, ?_⟩
    have h3 : 𝒟.chart (partner x) q = c.at' x / 𝒟.chart x p := by
      rw [eq_div_iff hr.chart_ne_zero, mul_comm]; exact hr.2.2.2
    rw [h3]; exact h2'.le

private lemma halfChart_of_lift {p : X.S} (hp : p ∈ 𝒟.dom c) (hl : 𝒟.proj c p ∈ 𝒟.neck c x ρ)
    (hρ : ρ < 1 / 2) (hpx : p ∈ 𝒟.cdisk x ρ) :
    𝒟.proj c p ∈ (𝒟.halfChart c x).source ∧ ‖𝒟.halfChart c x (𝒟.proj c p)‖ ≤ 2 * ρ ∧
      ‖4 * c.at' x / 𝒟.halfChart c x (𝒟.proj c p)‖ ≤ 2 * ρ := by
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hpx.2
  have hp1 : p ∈ 𝒟.disk x 1 := cdisk_subset_disk (by linarith) hpx
  have he := annulusChart_proj hp hp1
  have key : c.at' x = 0 ∨ (𝒟.chart x p ≠ 0 ∧ ‖c.at' x / 𝒟.chart x p‖ ≤ ρ) := by
    by_cases h0 : c.at' x = 0
    · exact Or.inl h0
    · have hr := relAt_trans h0 hp1 ((mem_dom_iff (disk_subset_cdisk _ _ hp1)).1 hp h0)
      refine Or.inr ⟨hr.chart_ne_zero, ?_⟩
      have h1 : 𝒟.trans c x p ∈ 𝒟.lifts c (𝒟.proj c p) := by
        rw [lifts_proj hp]; exact Or.inr ⟨x, hr⟩
      have h2 : 𝒟.trans c x p ∈ 𝒟.cdisk (partner x) ρ := (hl _ h1).resolve_left fun h =>
        partner_ne x (eq_of_mem (disk_subset_cdisk _ _ hr.2.2.1) (cdisk_mono (by linarith) h))
      have h3 : 𝒟.chart (partner x) (𝒟.trans c x p) = c.at' x / 𝒟.chart x p := by
        rw [eq_div_iff hr.chart_ne_zero, mul_comm]; exact hr.2.2.2
      rw [← h3]; exact h2.2
  refine ⟨mem_halfChart_source.2 ⟨mem_annulusChart_source hp hp1, ?_, ?_⟩, ?_, ?_⟩
  · rw [he]; exact hpx.2.trans_lt hρ
  · rw [he]
    refine key.imp id fun ⟨h1, h2⟩ => ?_
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 h1)] at h2
    nlinarith [norm_pos_iff.2 h1]
  · rw [halfChart_apply, he, norm_mul]
    norm_num; exact hpx.2
  · rw [halfChart_apply, he]
    rcases key with h | ⟨-, h2⟩
    · rw [h]; simpa using hρ0
    · rw [mul_div_mul_comm, norm_mul]; norm_num at h2 ⊢; linarith

lemma halfChart_of_mem_neck (ht : t ∈ 𝒟.neck c x ρ) (hρ : ρ < 1 / 2) :
    (t ∈ (𝒟.halfChart c x).source ∧ ‖𝒟.halfChart c x t‖ ≤ 2 * ρ ∧
      ‖4 * c.at' x / 𝒟.halfChart c x t‖ ≤ 2 * ρ) ∨
    (t ∈ (𝒟.halfChart c (partner x)).source ∧ ‖𝒟.halfChart c (partner x) t‖ ≤ 2 * ρ ∧
      ‖4 * c.at' (partner x) / 𝒟.halfChart c (partner x) t‖ ≤ 2 * ρ) := by
  obtain ⟨p, hp⟩ := lifts_nonempty t
  have hp2 : 𝒟.proj c p = t := hp.2
  subst hp2
  rcases ht p hp with h | h
  · exact Or.inl (halfChart_of_lift hp.1 ht hρ h)
  · exact Or.inr (halfChart_of_lift hp.1 (by rwa [neck_partner]) hρ h)

end Necks

/-! ## 2. Convergent families of surfaces with maps -/

/-- **Convergence of glued surfaces with maps** along the filter `l`: `(S_{c_n}, k_n, U_n) → (S_c, k, u)`.
The maps converge in `C⁰`: uniformly near the points of `S_c` which are not nodal, and on the necks to
the values at the nodal points; and `u` satisfies the stability condition by components. -/
structure ConvergentFamily (l : Filter ι) (𝒟 : SmallDiskStructure X) (Q : Type)
    [TopologicalSpace Q] where
  /-- the gluing parameter of the limit -/
  c : PlumbingPar X
  cc : ι → PlumbingPar X
  tendsto_c : Tendsto cc l (𝓝 c)
  /-- the almost complex structure of the limit -/
  k : AlmostComplexStructure E2 X.S
  kk : ι → AlmostComplexStructure E2 X.S
  agrees : 𝒟.AgreesOn k
  agrees' : ∀ n, 𝒟.AgreesOn (kk n)
  tendsto_k : Tendsto kk l (𝓝 k)
  /-- the map of the limit -/
  u : 𝒟.Glued c → Q
  U : ∀ n, 𝒟.Glued (cc n) → Q
  cont : Continuous u
  core : ∀ p ∈ 𝒟.dom c, p ∉ nodalPts X →
    Tendsto (fun z : ι × X.S => U z.1 (𝒟.proj (cc z.1) z.2)) (l ×ˢ 𝓝 p) (𝓝 (u (𝒟.proj c p)))
  neck : ∀ x : nodalPts X, c.at' x = 0 → ∀ V ∈ 𝓝 (u (𝒟.proj c x.1)), ∃ ρ > 0, ∀ᶠ n in l,
    MapsTo (U n) (𝒟.neck (cc n) x ρ) V
  stable : StableWith (𝒟.glueC c k agrees) u

namespace ConvergentFamily

/-- The limit `(S_c, k)`. -/
abbrev surf (A : ConvergentFamily l 𝒟 Q) : NodalSurface m := 𝒟.glueC A.c A.k A.agrees

/-- The surfaces `(S_{c_n}, k_n)`. -/
abbrev surfs (A : ConvergentFamily l 𝒟 Q) (n : ι) : NodalSurface m := 𝒟.glueC (A.cc n) (A.kk n) (A.agrees' n)

/-- Pull-back by a map of the index sets. -/
def pull (A : ConvergentFamily l 𝒟 Q) {ι' : Type} {l' : Filter ι'} (s : ι' → ι)
    (hs : Tendsto s l' l) : ConvergentFamily l' 𝒟 Q where
  c := A.c
  cc := A.cc ∘ s
  tendsto_c := A.tendsto_c.comp hs
  k := A.k
  kk := A.kk ∘ s
  agrees := A.agrees
  agrees' n := A.agrees' (s n)
  tendsto_k := A.tendsto_k.comp hs
  u := A.u
  U n := A.U (s n)
  cont := A.cont
  core p hp hn := (A.core p hp hn).comp (hs.prodMap tendsto_id)
  neck x h0 V hV := by
    obtain ⟨ρ, hρ, h⟩ := A.neck x h0 V hV
    exact ⟨ρ, hρ, hs.eventually h⟩
  stable := A.stable

end ConvergentFamily

/-! ## 3. Convergence of maps between glued surfaces -/

lemma GluedLim.pull {c : PlumbingPar X} {cc : ι → PlumbingPar X} {t : ∀ n, 𝒟.Glued (cc n)}
    {ζ : 𝒟.Glued c} (h : GluedLim 𝒟 𝒰 c cc t ζ) {ι' : Type} {𝒱 : Ultrafilter ι'} (s : ι' → ι)
    (hs : Tendsto s 𝒱 𝒰) : GluedLim 𝒟 𝒱 c (fun n => cc (s n)) (fun n => t (s n)) ζ := by
  obtain ⟨p, h1, h2, h3, q, h4, h5⟩ := h
  exact ⟨p, h1, h2, h3, q ∘ s, h4.comp hs, hs.eventually h5⟩

/-- **The convergence `f_n → f₀`** of maps `f_n : S_{c_n} → S'_{c'_n}` between glued surfaces along a
filter `l`: near every point which is not nodal the maps converge uniformly, read in `S` and `S'`
through lifts; and thin necks are mapped into thin necks. -/
structure IsoConv (l : Filter ι) (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure X')
    (cc : ι → PlumbingPar X) (cc' : ι → PlumbingPar X') (c : PlumbingPar X) (c' : PlumbingPar X')
    (f : ∀ n, 𝒟.Glued (cc n) → 𝒟'.Glued (cc' n)) (f₀ : 𝒟.Glued c → 𝒟'.Glued c') : Prop where
  core : ∀ p ∈ 𝒟.dom c, p ∉ nodalPts X → ∀ p' ∈ 𝒟'.dom c', p' ∉ nodalPts X' →
    𝒟'.proj c' p' = f₀ (𝒟.proj c p) → ∀ V ∈ 𝓝 p', ∃ W ∈ 𝓝 p, ∀ᶠ n in l, ∀ y ∈ W,
      ∃ y' ∈ V, f n (𝒟.proj (cc n) y) = 𝒟'.proj (cc' n) y'
  neck : ∀ ρ' > 0, ∃ ρ > 0, ∀ x : nodalPts X, c.at' x = 0 → ∃ x' : nodalPts X', c'.at' x' = 0 ∧
    f₀ (𝒟.proj c x.1) = 𝒟'.proj c' x'.1 ∧
      ∀ᶠ n in l, MapsTo (f n) (𝒟.neck (cc n) x ρ) (𝒟'.neck (cc' n) x' ρ')

namespace IsoConv

variable {cc : ι → PlumbingPar X} {cc' : ι → PlumbingPar X'} {c : PlumbingPar X}
  {c' : PlumbingPar X'} {f : ∀ n, 𝒟.Glued (cc n) → 𝒟'.Glued (cc' n)}
  {f₀ f₁ : 𝒟.Glued c → 𝒟'.Glued c'}

lemma pull (h : IsoConv l 𝒟 𝒟' cc cc' c c' f f₀) {ι' : Type} {l' : Filter ι'} (s : ι' → ι)
    (hs : Tendsto s l' l) : IsoConv l' 𝒟 𝒟' (fun n => cc (s n)) (fun n => cc' (s n)) c c'
      (fun n => f (s n)) f₀ where
  core p h1 h2 p' h3 h4 h5 V hV := by
    obtain ⟨W, hW, h6⟩ := h.core p h1 h2 p' h3 h4 h5 V hV
    exact ⟨W, hW, hs.eventually h6⟩
  neck ρ' hρ' := by
    obtain ⟨ρ, hρ, h1⟩ := h.neck ρ' hρ'
    refine ⟨ρ, hρ, fun x h0 => ?_⟩
    obtain ⟨x', h2, h3, h4⟩ := h1 x h0
    exact ⟨x', h2, h3, hs.eventually h4⟩

/-- Convergence of points is preserved. -/
theorem lim (h : IsoConv (𝒰 : Filter ι) 𝒟 𝒟' cc cc' c c' f f₀)
    (hc' : Tendsto cc' 𝒰 (𝓝 c'))
    (hf₀ : ∀ p ∈ 𝒟.dom c, p ∉ nodalPts X → ∃ p' ∈ 𝒟'.dom c', p' ∉ nodalPts X' ∧
      𝒟'.proj c' p' = f₀ (𝒟.proj c p))
    {t : ∀ n, 𝒟.Glued (cc n)} {ζ : 𝒟.Glued c} (ht : GluedLim 𝒟 𝒰 c cc t ζ) :
    GluedLim 𝒟' 𝒰 c' cc' (fun n => f n (t n)) (f₀ ζ) := by
  classical
  obtain ⟨p, hp, hn, rfl, q, hq, htq⟩ := ht
  obtain ⟨p', hp', hn', he⟩ := hf₀ p hp hn
  obtain ⟨V₀, hV₀, -, hV₀d, -, hV₀i⟩ := exists_nbhd hp' hn'
  have key : ∀ V ∈ 𝓝 p', ∀ᶠ n in 𝒰, ∃ y' ∈ V, f n (t n) = 𝒟'.proj (cc' n) y' := fun V hV => by
    obtain ⟨W, hW, h1⟩ := h.core p hp hn p' hp' hn' he V hV
    filter_upwards [h1, hq.eventually hW, htq] with n a b d
    rw [d]; exact a _ b
  have hex : ∀ n, ∃ y, (∃ y' ∈ V₀, f n (t n) = 𝒟'.proj (cc' n) y') →
      y ∈ V₀ ∧ f n (t n) = 𝒟'.proj (cc' n) y := fun n => by
    by_cases h1 : ∃ y' ∈ V₀, f n (t n) = 𝒟'.proj (cc' n) y'
    · exact ⟨h1.choose, fun _ => h1.choose_spec⟩
    · exact ⟨p', fun h2 => absurd h2 h1⟩
  choose y hy using hex
  refine ⟨p', hp', hn', he, y, ?_, (key V₀ hV₀).mono fun n hn => (hy n hn).2⟩
  refine tendsto_def.2 fun V hV => ?_
  filter_upwards [key V₀ hV₀, key _ (inter_mem hV hV₀), hc'.eventually hV₀d] with n a b d
  obtain ⟨y', h1, h2⟩ := b
  have h3 : y n = y' := hV₀i _ d (hy n a).1 h1.2 ((hy n a).2.symm.trans h2)
  rw [mem_preimage, h3]; exact h1.1

/-- **The limit is unique** on the points which are not nodal. -/
theorem unique [NeBot l] (h : IsoConv l 𝒟 𝒟' cc cc' c c' f f₀)
    (h' : IsoConv l 𝒟 𝒟' cc cc' c c' f f₁) (hc' : Tendsto cc' l (𝓝 c'))
    (hf₀ : ∀ p ∈ 𝒟.dom c, p ∉ nodalPts X → ∃ p' ∈ 𝒟'.dom c', p' ∉ nodalPts X' ∧
      𝒟'.proj c' p' = f₀ (𝒟.proj c p))
    (hf₁ : ∀ p ∈ 𝒟.dom c, p ∉ nodalPts X → ∃ p' ∈ 𝒟'.dom c', p' ∉ nodalPts X' ∧
      𝒟'.proj c' p' = f₁ (𝒟.proj c p)) {p : X.S} (hp : p ∈ 𝒟.dom c) (hn : p ∉ nodalPts X) :
    f₀ (𝒟.proj c p) = f₁ (𝒟.proj c p) := by
  have hle : ((Ultrafilter.of l : Ultrafilter ι) : Filter ι) ≤ l := Ultrafilter.of_le l
  have ht : GluedLim 𝒟 (Ultrafilter.of l) c cc (fun n => 𝒟.proj (cc n) p) (𝒟.proj c p) :=
    ⟨p, hp, hn, rfl, fun _ => p, tendsto_const_nhds, Eventually.of_forall fun _ => rfl⟩
  exact gluedLim_unique (hc'.mono_left hle)
    ((h.pull id hle).lim (hc'.mono_left hle) hf₀ ht)
    ((h'.pull id hle).lim (hc'.mono_left hle) hf₁ ht)

end IsoConv

/-- A criterion by ultrafilters for the convergence near a point. -/
lemma isoConv_core_of_ultrafilters {cc : ι → PlumbingPar X} {cc' : ι → PlumbingPar X'}
    {c' : PlumbingPar X'} {f : ∀ n, 𝒟.Glued (cc n) → 𝒟'.Glued (cc' n)}
    {ζ : 𝒟'.Glued c'} {p : X.S} (hc' : Tendsto cc' l (𝓝 c'))
    (h : ∀ 𝒱 : Ultrafilter (ι × X.S), (𝒱 : Filter (ι × X.S)) ≤ l ×ˢ 𝓝 p →
      GluedLim 𝒟' 𝒱 c' (fun z => cc' z.1) (fun z => f z.1 (𝒟.proj (cc z.1) z.2)) ζ)
    {p' : X'.S} (hp' : p' ∈ 𝒟'.dom c') (he : 𝒟'.proj c' p' = ζ) {V : Set X'.S}
    (hV : V ∈ 𝓝 p') : ∃ W ∈ 𝓝 p, ∀ᶠ n in l, ∀ y ∈ W,
      ∃ y' ∈ V, f n (𝒟.proj (cc n) y) = 𝒟'.proj (cc' n) y' := by
  have key : ∀ᶠ z in l ×ˢ 𝓝 p, ∃ y' ∈ V, f z.1 (𝒟.proj (cc z.1) z.2) = 𝒟'.proj (cc' z.1) y' := by
    by_contra hcon
    have h1 : NeBot ((l ×ˢ 𝓝 p) ⊓ 𝓟 {z : ι × X.S |
        ¬ ∃ y' ∈ V, f z.1 (𝒟.proj (cc z.1) z.2) = 𝒟'.proj (cc' z.1) y'}) :=
      frequently_iff_neBot.1 (not_eventually.1 hcon)
    have h2 := Ultrafilter.of_le ((l ×ˢ 𝓝 p) ⊓ 𝓟 {z : ι × X.S |
        ¬ ∃ y' ∈ V, f z.1 (𝒟.proj (cc z.1) z.2) = 𝒟'.proj (cc' z.1) y'})
    have h3 := h2.trans inf_le_left
    have h4 := le_principal_iff.1 (h2.trans inf_le_right)
    have h5 := h _ h3
    rw [← he] at h5
    obtain ⟨q, hq, hq'⟩ := h5.exists_lift (hc'.comp (tendsto_fst.mono_left h3)) hp'
    obtain ⟨z, a, b, d⟩ := ((hq.eventually hV).and (hq'.and h4)).exists
    exact d ⟨_, a, b⟩
  obtain ⟨A, hA, W, hW, hAW⟩ := mem_prod_iff.1 key
  exact ⟨W, hW, by filter_upwards [hA] with n hn y hy using hAW (mk_mem_prod hn hy)⟩

/-- An isomorphism maps points which are not nodal to such points. -/
lemma exists_lift_iso {c : PlumbingPar X} {k : AlmostComplexStructure E2 X.S} {hk : 𝒟.AgreesOn k}
    {c' : PlumbingPar X'} {k' : AlmostComplexStructure E2 X'.S} {hk' : 𝒟'.AgreesOn k'}
    (φ₀ : (𝒟.glueC c k hk).Iso (𝒟'.glueC c' k' hk')) {p : X.S} (hp : p ∈ 𝒟.dom c)
    (hn : p ∉ nodalPts X) : ∃ p' ∈ 𝒟'.dom c', p' ∉ nodalPts X' ∧
      𝒟'.proj c' p' = φ₀.φ (𝒟.proj c p) := by
  obtain ⟨p', h1, h2⟩ := lifts_nonempty (𝒟 := 𝒟') (c := c') (φ₀.φ (𝒟.proj c p))
  refine ⟨p', h1, fun h => ?_, h2⟩
  have h3 : φ₀.φ (𝒟.proj c p) ∈ nodalPts (𝒟'.glueC c' k' hk') := (mem_nodalPts_glueC hk').2
    ⟨⟨p', h⟩, (nodal_mem_dom_iff ⟨p', h⟩).1 h1, h2⟩
  exact proj_notMem_nodalPts hk hp hn ((mem_nodalPts_iso φ₀).1 h3)

/-! ## 4. Lemma 3.4 -/

namespace ConvergentFamily

/-- The maps converge along the degenerating family. -/
theorem mapsTend (A : ConvergentFamily (𝒰 : Filter ι) 𝒟 Q)
    {Φ : Degeneration 𝒰 (halfDiscs (c := A.c) A.agrees)
      (fun n => 𝒟.glueC (A.cc n) (A.kk n) (A.agrees' n))}
    (h1 : ∀ t ζ, Φ.Lim t ζ ↔ GluedLim 𝒟 𝒰 A.c A.cc t ζ)
    (h2 : ∀ ξ n, Φ.c ξ n = 4 * (A.cc n).at' (unglued A.agrees ξ))
    (h3 : ∀ ξ n, Φ.W ξ n = 𝒟.halfChart (A.cc n) (unglued A.agrees ξ)) : MapsTend Φ A.U A.u where
  cont := A.cont
  lim t ζ ht := by
    obtain ⟨p, hp, hn, rfl, q, hq, htq⟩ := (h1 t ζ).1 ht
    have h4 := (A.core p hp hn).comp (tendsto_id.prodMk hq)
    exact h4.congr' (htq.mono fun n hn => by simp only [comp, id, hn])
  esc t ξ ht := by
    refine tendsto_def.2 fun V hV => ?_
    obtain ⟨ρ, hρ, h4⟩ := A.neck (unglued A.agrees ξ) (unglued_at A.agrees ξ) V
      (by rw [proj_unglued]; exact hV)
    filter_upwards [h4, Φ.mem_neckNbhd_of_esc ht (show 0 < 2 * ρ by linarith)] with n a b
    refine a ?_
    obtain ⟨b1, b2, b3⟩ := b
    rw [h3] at b1 b2 b3
    rw [h2] at b3
    exact mem_neck_of_halfChart b1 b2 b3

/-- Lemma 3.4 along an ultrafilter, in terms of convergent points. -/
theorem exists_limit_lim [T2Space Q] (A : ConvergentFamily (𝒰 : Filter ι) 𝒟 Q)
    (A' : ConvergentFamily (𝒰 : Filter ι) 𝒟' Q) (φ : ∀ n, (A.surfs n).Iso (A'.surfs n))
    (hφ : ∀ᶠ n in 𝒰, ∀ t, A'.U n ((φ n).φ t) = A.U n t) :
    ∃ φ₀ : A.surf.Iso A'.surf, (∀ ζ, A'.u (φ₀.φ ζ) = A.u ζ) ∧
      (∀ t ζ, GluedLim 𝒟 𝒰 A.c A.cc t ζ →
        GluedLim 𝒟' 𝒰 A'.c A'.cc (fun n => (φ n).φ (t n)) (φ₀.φ ζ)) ∧
      ∀ ρ' > 0, ∃ ρ > 0, ∀ x : nodalPts X, A.c.at' x = 0 → ∃ x' : nodalPts X', A'.c.at' x' = 0 ∧
        φ₀.φ (𝒟.proj A.c x.1) = 𝒟'.proj A'.c x'.1 ∧
          ∀ᶠ n in 𝒰, MapsTo (φ n).φ (𝒟.neck (A.cc n) x ρ) (𝒟'.neck (A'.cc n) x' ρ') := by
  obtain ⟨Φ, a1, a2, a3⟩ := exists_gluedDegeneration A.agrees A.agrees' A.tendsto_c
    (chartsConverge_of_tendsto A.tendsto_k)
  obtain ⟨Φ', b1, b2, b3⟩ := exists_gluedDegeneration A'.agrees A'.agrees' A'.tendsto_c
    (chartsConverge_of_tendsto A'.tendsto_k)
  let I : IsoData Φ Φ' A.U A.u A'.U A'.u :=
    ⟨φ, hφ, A.mapsTend a1 a2 a3, A'.mapsTend b1 b2 b3, A.stable, A'.stable⟩
  obtain ⟨φ₀, h1, h2, h3⟩ := I.exists_limit_iso
  refine ⟨φ₀, h1, fun t ζ ht => (b1 _ _).1 (h2 t ζ ((a1 t ζ).2 ht)), fun ρ' hρ' => ?_⟩
  obtain ⟨ρ, hρ, hρ1, h4⟩ := h3 (min (2 * ρ') 1) (lt_min (by linarith) one_pos) (min_le_right _ _)
  refine ⟨ρ / 4, by positivity, fun x h0 => ?_⟩
  obtain ⟨ξ, hξ⟩ := exists_unglued_eq (𝒟 := 𝒟) A.agrees h0
  obtain ⟨ξ', h5, h6⟩ := h4 ξ
  obtain ⟨η', h5', h6'⟩ := h4 (partner ξ)
  -- the partner of the image is the image of the partner
  have hη : η' = partner ξ' := by

    have e1 : s(ξ.1, (partner ξ).1) ∈ A.surf.nodes := pair_mem ξ
    have e2 : s(φ₀.φ ξ.1, φ₀.φ (partner ξ).1) ∈ A'.surf.nodes := by
      rw [← φ₀.nodes]; exact ⟨_, e1, rfl⟩
    rw [h5, h5'] at e2
    exact mem_nodes_iff.1 e2
  have key : ∀ (η : nodalPts A.surf) (η' : nodalPts A'.surf), (∀ᶠ n in 𝒰,
      MapsTo (I.φ n).φ (Φ.neckNbhd η ρ n) (Φ'.neckNbhd η' (min (2 * ρ') 1) n)) →
      ∀ᶠ n in 𝒰, ∀ t, t ∈ (𝒟.halfChart (A.cc n) (unglued A.agrees η)).source →
        ‖𝒟.halfChart (A.cc n) (unglued A.agrees η) t‖ ≤ 2 * (ρ / 4) →
        ‖4 * (A.cc n).at' (unglued A.agrees η) /
          𝒟.halfChart (A.cc n) (unglued A.agrees η) t‖ ≤ 2 * (ρ / 4) →
        (φ n).φ t ∈ 𝒟'.neck (A'.cc n) (unglued A'.agrees η') ρ' := fun η η' hη => by
    filter_upwards [hη] with n hn t c1 c2 c3
    have c4 : t ∈ Φ.neckNbhd η ρ n :=
      ⟨by rw [a3]; exact c1, by rw [a3]; linarith, by rw [a3, a2]; linarith⟩
    obtain ⟨d1, d2, d3⟩ := hn c4
    rw [b3] at d1 d2 d3
    rw [b2] at d3
    exact mem_neck_of_halfChart d1 (d2.trans_le (min_le_left _ _)) (d3.trans_le (min_le_left _ _))
  refine ⟨unglued A'.agrees ξ', unglued_at _ _, ?_, ?_⟩
  · rw [proj_unglued, ← h5, ← hξ, proj_unglued]
  · filter_upwards [key ξ ξ' h6, key _ _ h6'] with n c1 c2 t ht
    rcases halfChart_of_mem_neck ht (by linarith) with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩
    · exact c1 t (by rw [hξ]; exact d1) (by rw [hξ]; exact d2) (by rw [hξ]; exact d3)
    · have h7 := c2 t (by rw [unglued_partner, hξ]; exact d1) (by rw [unglued_partner, hξ]; exact d2)
        (by rw [unglued_partner, hξ]; exact d3)
      rwa [hη, unglued_partner, neck_partner] at h7

/-- **Memoir Lemma 3.4**, along an ultrafilter: isomorphisms `φ_n : S_{c_n} → S'_{c'_n}` with
`U'_n ∘ φ_n = U_n` between two convergent families of surfaces with maps converge to an isomorphism
`φ₀ : S_c → S'_{c'}` with `u' ∘ φ₀ = u`. -/
theorem exists_limit [T2Space Q] (A : ConvergentFamily (𝒰 : Filter ι) 𝒟 Q)
    (A' : ConvergentFamily (𝒰 : Filter ι) 𝒟' Q) (φ : ∀ n, (A.surfs n).Iso (A'.surfs n))
    (hφ : ∀ᶠ n in 𝒰, ∀ t, A'.U n ((φ n).φ t) = A.U n t) :
    ∃ φ₀ : A.surf.Iso A'.surf, (∀ ζ, A'.u (φ₀.φ ζ) = A.u ζ) ∧
      IsoConv 𝒰 𝒟 𝒟' A.cc A'.cc A.c A'.c (fun n => (φ n).φ) φ₀.φ := by
  obtain ⟨φ₀, h1, h2, h3⟩ := A.exists_limit_lim A' φ hφ
  refine ⟨φ₀, h1, ⟨fun p hp hn p' hp' hn' he V hV => ?_, h3⟩⟩
  refine isoConv_core_of_ultrafilters A'.tendsto_c (fun 𝒱 h𝒱 => ?_) hp' he hV
  have hs : Tendsto Prod.fst (𝒱 : Filter (ι × X.S)) 𝒰 := tendsto_fst.mono_left h𝒱
  obtain ⟨φ₁, -, h5, -⟩ := (A.pull Prod.fst hs).exists_limit_lim (A'.pull Prod.fst hs)
    (fun z => φ z.1) (hs.eventually hφ)
  have h6 : GluedLim 𝒟 𝒰 A.c A.cc (fun n => 𝒟.proj (A.cc n) p) (𝒟.proj A.c p) :=
    ⟨p, hp, hn, rfl, fun _ => p, tendsto_const_nhds, Eventually.of_forall fun _ => rfl⟩
  have h7 := (h2 _ _ h6).pull Prod.fst hs
  have h8 := h5 _ _ (h6.pull Prod.fst hs)
  have h9 : φ₀.φ (𝒟.proj A.c p) = φ₁.φ (𝒟.proj A.c p) :=
    gluedLim_unique (A'.pull Prod.fst hs).tendsto_c h7 h8
  rw [h9]
  exact h5 _ _ ⟨p, hp, hn, rfl, Prod.snd, tendsto_snd.mono_left h𝒱,
    Eventually.of_forall fun _ => rfl⟩

end ConvergentFamily

/-! ## 5. The glued maps -/

section Glued

open GWMemoir.Neck (IsCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {β : ℝ → ℝ}
  {ψ : nodalPts X → OpenPartialHomeomorph Q E} {c : PlumbingPar X} {cc : ι → PlumbingPar X}
  {f : X.S → Q} {ff : ι → X.S → Q}

/-- **The glued maps converge near the points which are not nodal.** -/
theorem core_gluedMap (hc : Tendsto cc l (𝓝 c))
    (hf : ∀ p, Tendsto (fun z : ι × X.S => ff z.1 z.2) (l ×ˢ 𝓝 p) (𝓝 (f p)))
    (hβ : IsCutoff β) (hψ : ∀ n, 𝒟.GlueCharts ψ (ff n)) (hψ₀ : 𝒟.GlueCharts ψ f) (hl : LongNecks c)
    {p : X.S} (hp : p ∈ 𝒟.dom c) (hn : p ∉ nodalPts X) :
    Tendsto (fun z : ι × X.S => 𝒟.gluedMap (cc z.1) β ψ (ff z.1) (𝒟.proj (cc z.1) z.2)) (l ×ˢ 𝓝 p)
      (𝓝 (𝒟.gluedMap c β ψ f (𝒟.proj c p))) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun 𝒱 h𝒱 => ?_
  have h1 : Tendsto Prod.fst (𝒱 : Filter (ι × X.S)) l := tendsto_fst.mono_left h𝒱
  have h2 : Tendsto Prod.snd (𝒱 : Filter (ι × X.S)) (𝓝 p) := tendsto_snd.mono_left h𝒱
  rw [gluedMap_proj hβ hψ₀ hp]
  refine (tendsto_preGlue (𝒰 := 𝒱) (cc := fun z => cc z.1) (ff := fun z => ff z.1) (hc.comp h1)
    (fun q p' hq => (hf p').comp (h1.prodMk hq)) hβ (fun z => hψ z.1) hψ₀ hl hp hn h2).congr' ?_
  filter_upwards [mem_dom_of_tendsto (𝒟 := 𝒟) (hc.comp h1) h2 hp hn] with z hz
  exact (gluedMap_proj hβ (hψ z.1) hz).symm

/-- **The glued maps converge along the necks.** -/
theorem neck_gluedMap (hc : Tendsto cc l (𝓝 c))
    (hf : ∀ p, Tendsto (fun z : ι × X.S => ff z.1 z.2) (l ×ˢ 𝓝 p) (𝓝 (f p)))
    (hβ : IsCutoff β) (hψ : ∀ n, 𝒟.GlueCharts ψ (ff n)) (hψ₀ : 𝒟.GlueCharts ψ f)
    (hm : ∀ x : nodalPts X, f (partner x).1 = f x.1) {x : nodalPts X} (h0 : c.at' x = 0) {V : Set Q}
    (hV : V ∈ 𝓝 (𝒟.gluedMap c β ψ f (𝒟.proj c x.1))) : ∃ ρ > 0, ∀ᶠ n in l,
      MapsTo (𝒟.gluedMap (cc n) β ψ (ff n)) (𝒟.neck (cc n) x ρ) V := by
  rw [gluedMap_nodal hβ hψ₀ h0] at hV
  have key : ∀ᶠ z in l ×ˢ 𝓝[>] (0 : ℝ),
      MapsTo (𝒟.gluedMap (cc z.1) β ψ (ff z.1)) (𝒟.neck (cc z.1) x z.2) V := by
    by_contra hcon
    have h1 := frequently_iff_neBot.1 (not_eventually.1 hcon)
    have h2 := Ultrafilter.of_le ((l ×ˢ 𝓝[>] (0 : ℝ)) ⊓ 𝓟 {z : ι × ℝ |
      ¬ MapsTo (𝒟.gluedMap (cc z.1) β ψ (ff z.1)) (𝒟.neck (cc z.1) x z.2) V})
    set 𝒱 := Ultrafilter.of ((l ×ˢ 𝓝[>] (0 : ℝ)) ⊓ 𝓟 {z : ι × ℝ |
      ¬ MapsTo (𝒟.gluedMap (cc z.1) β ψ (ff z.1)) (𝒟.neck (cc z.1) x z.2) V})
    have h3 := h2.trans inf_le_left
    have h4 := le_principal_iff.1 (h2.trans inf_le_right)
    have hs : Tendsto Prod.fst (𝒱 : Filter (ι × ℝ)) l := tendsto_fst.mono_left h3
    have hr : Tendsto Prod.snd (𝒱 : Filter (ι × ℝ)) (𝓝 0) :=
      (tendsto_snd.mono_left h3).mono_right nhdsWithin_le_nhds
    have h5 : ∀ᶠ z : ι × ℝ in 𝒱, ∃ p ∈ 𝒟.dom (cc z.1), 𝒟.proj (cc z.1) p ∈ 𝒟.neck (cc z.1) x z.2 ∧
        𝒟.preGlue (cc z.1) β ψ (ff z.1) p ∉ V := by
      filter_upwards [h4] with z hz
      simp only [MapsTo, not_forall] at hz
      obtain ⟨t, ht, htV⟩ := hz
      obtain ⟨p, hp, rfl⟩ := lifts_nonempty t
      exact ⟨p, hp, ht, by rwa [← gluedMap_proj hβ (hψ z.1) hp]⟩
    have := nonempty_nodalSurface X
    obtain ⟨p, hp⟩ := h5.choice
    have hsmall : ∀ᶠ z : ι × ℝ in 𝒱, z.2 < 1 := hr.eventually_lt_const one_pos
    have hx0 : ∀ y : nodalPts X, 𝒟.pt y 0 = y.1 := fun y => by
      rw [← 𝒟.zero y]; exact pt_chart (𝒟.mem y)
    -- the lifts near `y = x` or `y = x'`
    have main : ∀ y : nodalPts X, c.at' y = 0 → f y.1 = f x.1 →
        (∀ z : ι × ℝ, 𝒟.neck (cc z.1) y z.2 = 𝒟.neck (cc z.1) x z.2) →
        (∀ᶠ z in 𝒱, p z ∈ 𝒟.cdisk y z.2) → False := fun y hy0 hfy hneck hy => by
      have b1 : Tendsto p 𝒱 (𝓝 y.1) := by
        rw [← hx0 y]
        have h7 : Tendsto (fun z => 𝒟.chart y (p z)) 𝒱 (𝓝 0) :=
          squeeze_zero_norm' (hy.mono fun z h => h.2) hr
        refine (tendsto_pt h7 (by simp)).congr' ?_
        filter_upwards [hy] with z a using pt_chart a.1
      have b2 : Tendsto (fun z => 𝒟.trans (cc z.1) y (p z)) 𝒱 (𝓝 (partner y).1) := by
        rw [← hx0 (partner y)]
        have h7 : Tendsto (fun z : ι × ℝ => (cc z.1).at' y / 𝒟.chart y (p z)) 𝒱 (𝓝 0) := by
          refine squeeze_zero_norm' ?_ hr
          filter_upwards [hy, hp, hsmall] with z a b d
          by_cases h0' : (cc z.1).at' y = 0
          · rw [h0', zero_div, norm_zero]; exact (norm_nonneg _).trans a.2
          · have e1 : p z ∈ 𝒟.disk y 1 := cdisk_subset_disk d a
            have hr' := relAt_trans h0' e1 ((mem_dom_iff (disk_subset_cdisk _ _ e1)).1 b.1 h0')
            have e2 : 𝒟.trans (cc z.1) y (p z) ∈ 𝒟.lifts (cc z.1) (𝒟.proj (cc z.1) (p z)) := by
              rw [lifts_proj b.1]; exact Or.inr ⟨y, hr'⟩
            have e3 : 𝒟.trans (cc z.1) y (p z) ∈ 𝒟.cdisk (partner y) z.2 := by
              have b2 := b.2.1
              rw [← hneck] at b2
              exact (b2 _ e2).resolve_left fun h => partner_ne y
                (eq_of_mem (disk_subset_cdisk _ _ hr'.2.2.1) (cdisk_mono d.le h))
            have e4 : 𝒟.chart (partner y) (𝒟.trans (cc z.1) y (p z)) =
                (cc z.1).at' y / 𝒟.chart y (p z) := by
              rw [eq_div_iff hr'.chart_ne_zero, mul_comm]; exact hr'.2.2.2
            rw [← e4]; exact e3.2
        exact tendsto_pt h7 (by simp)
      have h8 := tendsto_preGlue_nodal (𝒰 := 𝒱) (cc := fun z => cc z.1) (ff := fun z => ff z.1)
        (hc.comp hs) (fun q p' hq => (hf p').comp (hs.prodMk hq)) hβ (fun z => hψ z.1) hψ₀ (hm y) b1 b2
      rw [hfy] at h8
      obtain ⟨z, a, b⟩ := ((h8.eventually hV).and hp).exists
      exact b.2.2 a
    have h6 : ∀ᶠ z : ι × ℝ in 𝒱, p z ∈ 𝒟.cdisk x z.2 ∨ p z ∈ 𝒟.cdisk (partner x) z.2 :=
      hp.mono fun z h => h.2.1 _ (mem_lifts_proj h.1)
    rcases Ultrafilter.eventually_or.1 h6 with h | h
    · exact main x h0 rfl (fun _ => rfl) h
    · exact main (partner x) (by rw [c.at_partner]; exact h0) (hm x) (fun z => neck_partner _ _) h
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_prod_iff.1 key
  obtain ⟨ρ, hρ, hρ0⟩ := (nonempty_of_mem (inter_mem hB self_mem_nhdsWithin) :
    (B ∩ Ioi (0 : ℝ)).Nonempty)
  exact ⟨ρ, hρ0, by filter_upwards [hA] with n hn using hAB (mk_mem_prod hn hρ)⟩

end Glued

end GWMemoir.General

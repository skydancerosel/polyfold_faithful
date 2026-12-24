import GWMemoir.General.JFamilyPathEstimates
import GWMemoir.General.JFamilyUniformParametrices

/-!
# Propositions 4.23 and 4.25 for the filled section of a path of almost complex structures

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017), §4.4–4.5,
Propositions 4.23 and 4.25, and Theorem 1.12 with the paragraph after Remark 1.13.

The filled section of the path is `F(a, (t, v), η) = f̂_{J_0}(a, v, η) + χ(t) ĝ_S(a, v, η)`.  For fixed `t` it is `Θ_t f̂_{J_t}` with
isomorphisms `Θ_t(p)` of the fibres.  Hence the linearizations of `F` are Fredholm operators if those of `f̂_{J_t}` are, the index is
larger by one and does not depend on `t`, and the compactness property of Proposition 4.23 holds for `F`.

## Main results

* `isScFredholm_of_local`, `scIndex_eq_of_local`, `hasCompactLinearizations_of_local`: the statements of Proposition 4.23 on a
  convex set follow from those near each of its points;
* **`PathChart.familyEstimates`**: Propositions 4.23 and 4.25 for the filled section of the path, from those for all `J_t`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir.General

/-! ## 1. From small sets to convex sets -/

section Local

variable {E F : ScBanach} {B : Set (E 0)} {f : E 0 → F 0} {A H : Submodule ℝ (E 0)}

/-- The statements of Propositions 4.23 and 4.25 near the point `q`, at all smooth points of a neighbourhood. -/
def HasFilledEstimatesNear (f : E 0 → F 0) (A H : Submodule ℝ (E 0)) (q : E 0) : Prop :=
  ∃ N : Set (E 0), IsOpen N ∧ q ∈ N ∧ ∃ hN : IsScSmooth N f, ∀ (e : E 0) (he : e ∈ E.smooth), e ∈ N → FilledEstimates N f A H he hN

variable (hB : IsOpen B) (hf : IsScSmooth B f) (hloc : ∀ q ∈ B, HasFilledEstimatesNear f A H q)

private lemma smooth_of_lvl {x : E 1} (hs : x ∈ E.smoothLvl 1) : E.toBase 1 x ∈ E.smooth :=
  E.mem_smooth_iff.2 (E.mem_smoothLvl_iff.1 hs)

include hB hloc in
/-- Near every point of `B` the statements hold on an open subset of `B`. -/
private lemma exists_sub {q : E 0} (hq : q ∈ B) : ∃ (M : Set (E 0)) (hM : IsOpen M) (hs : M ⊆ B), q ∈ M ∧
    ∀ (e : E 0) (he : e ∈ E.smooth), e ∈ M → FilledEstimates M f A H he (hf.of_subset (relOpen_of_isOpen hM).isScDomain hs) := by
  obtain ⟨N, hN, hqN, hNf, h⟩ := hloc q hq
  exact ⟨N ∩ B, hN.inter hB, inter_subset_right, ⟨hqN, hq⟩, fun e he heM => (h e he heM.1).mono (hN.inter hB) inter_subset_left⟩

include hB hloc in
/-- The linearizations are sc-Fredholm at all smooth points of `B`. -/
theorem isScFredholm_of_local {x : E 1} (hx : x ∈ E.lvlSet B 1) (hs : x ∈ E.smoothLvl 1) : IsScFredholm (derivOpAt hf hx hs) := by
  obtain ⟨M, hM, hMB, hq, h⟩ := exists_sub hB hf hloc (show E.toBase 1 x ∈ B from hx)
  have h1 := (h _ (smooth_of_lvl hs) hq).isScFredholm x hq hs
  rwa [derivOpAt_eq_of_subset (relOpen_of_isOpen hM).isScDomain hMB hf hq hs] at h1

include hB hloc in
/-- **The index is the same at all smooth points of a convex set.** -/
theorem scIndex_eq_of_local (hconv : Convex ℝ B) {x : E 1} (hx : x ∈ E.lvlSet B 1) (hs : x ∈ E.smoothLvl 1)
    {x' : E 1} (hx' : x' ∈ E.lvlSet B 1) (hs' : x' ∈ E.smoothLvl 1) :
    scIndex (derivOpAt hf hx hs) = scIndex (derivOpAt hf hx' hs') := by
  let γ : ℝ → E 1 := fun s => x + s • (x' - x)
  have hγs : ∀ s, γ s ∈ E.smoothLvl 1 := fun s => by
    change E.toBase 1 (γ s) ∈ E.smooth
    have e : E.toBase 1 (γ s) = E.toBase 1 x + s • (E.toBase 1 x' - E.toBase 1 x) := by simp [γ]
    rw [e]
    exact E.smooth.add_mem (smooth_of_lvl hs) (E.smooth.smul_mem s (E.smooth.sub_mem (smooth_of_lvl hs') (smooth_of_lvl hs)))
  have hγc : Continuous γ := by fun_prop
  have hγB : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ E.lvlSet B 1 := fun s hs => by
    change E.toBase 1 (γ s) ∈ B
    have e : E.toBase 1 (γ s) = E.toBase 1 x + s • (E.toBase 1 x' - E.toBase 1 x) := by simp [γ]
    rw [e]; exact hconv.add_smul_sub_mem hx hx' hs
  let φ : ℝ → ℤ := fun s => fredholmIndex (scDeriv B f (γ s))
  have h1 : ∀ {y : E 1} (hy : y ∈ E.lvlSet B 1) (hys : y ∈ E.smoothLvl 1),
      scIndex (derivOpAt hf hy hys) = fredholmIndex (scDeriv B f y) := fun hy hys => by
    rw [scIndex_eq_fredholmIndex, derivOpAt_zero]
  have key : φ 0 = φ 1 := by
    refine isPreconnected_Icc.constant (f := φ) (s := Icc (0 : ℝ) 1) (fun s hs => ?_) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    obtain ⟨M, hM, hMB, hq, h⟩ := exists_sub hB hf hloc (hγB s hs)
    have hev : ∀ᶠ s' in 𝓝 s, γ s' ∈ E.lvlSet M 1 := hγc.continuousAt.eventually ((E.isOpen_lvlSet hM 1).mem_nhds hq)
    refine (tendsto_const_nhds (x := φ s)).congr' (eventually_nhdsWithin_of_eventually_nhds (hev.mono fun s' hs' => ?_))
    have h2 := (h _ (smooth_of_lvl (hγs s)) hq).scIndex_eq (γ s) hq (hγs s) (γ s') hs' (hγs s')
    rw [derivOpAt_eq_of_subset (relOpen_of_isOpen hM).isScDomain hMB hf hq (hγs s),
      derivOpAt_eq_of_subset (relOpen_of_isOpen hM).isScDomain hMB hf hs' (hγs s'), h1, h1] at h2
    exact h2
  have e0 : γ 0 = x := by simp [γ]
  have e1 : γ 1 = x' := by simp [γ]
  rw [h1, h1]
  change fredholmIndex (scDeriv B f (γ 0)) = fredholmIndex (scDeriv B f (γ 1)) at key
  rwa [e0, e1] at key

include hB hf hloc in
/-- **The compactness property is local.** -/
theorem hasCompactLinearizations_of_local (hA : A ≤ E.smooth) : HasCompactLinearizations B f A H := by
  intro K hK hKH hKs n p p₀ h y z hp hp₀ hlim hh hb hD hy hz
  obtain ⟨M, hM, hMB, hq, hest⟩ := exists_sub hB hf hloc hp₀
  have hev : ∀ᶠ j in atTop, E.incl n (p j) ∈ E.lvlSet M n := hlim.eventually ((E.isOpen_lvlSet hM n).mem_nhds hq)
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 hev
  have hpM : ∀ j, p (j + j₀) ∈ E.lvlSet M (n + 1) := fun j => hj₀ (j + j₀) (by omega)
  have hsm : E.toBase (n + 1) (p (0 + j₀)) ∈ E.smooth := (sup_le hA hKs) (hp _).1
  obtain ⟨M₁, hM₁⟩ := hb
  obtain ⟨M₂, hM₂⟩ := hz
  obtain ⟨h₀, φ, hφ, hlim'⟩ := (hest _ hsm (hpM 0)).compact K hK hKH hKs n (fun j => p (j + j₀)) p₀ (fun j => h (j + j₀))
    (fun j => y (j + j₀)) (fun j => z (j + j₀)) (fun j => ⟨(hp _).1, hpM j⟩) hq (hlim.comp (tendsto_add_atTop_nat j₀))
    (fun j => hh _) ⟨M₁, fun j => hM₁ _⟩ (fun j => by
      rw [levelDeriv_eq_of_subset (relOpen_of_isOpen hM).isScDomain hMB hf.isSc1 (hpM j)]; exact hD _)
    (hy.comp (tendsto_add_atTop_nat j₀)) ⟨M₂, fun j => hM₂ _⟩
  exact ⟨h₀, fun j => φ j + j₀, fun a b hab => by simpa using hφ hab, hlim'⟩

end Local

/-! ## 2. The filled section of the path -/

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q]
  {om : SymplecticForm E Q} {m : ℕ} {δ : ℕ → ℝ} {P : CayleyPath om}

open GoodData

namespace PathChart

variable (A : PathChart m δ P)

/-- **Propositions 4.23 and 4.25 for the filled section of the path**, if they hold for the filled sections of all `J_t` near the
points of `O`. -/
theorem familyEstimates (h : ∀ t, ∀ q ∈ A.D.fillOpen (P.J t) A.o A.hβ, q ∈ A.V.W →
    HasFilledEstimatesNear (E := A.D.ParSp) (F := A.D.Fu (P.J t)) (fill (J := P.J t) A.hβ (A.short t)) A.D.finSub A.D.etaSub q) :
    A.FamilyEstimates := by
  intro e₀ he₀ hW₀
  set L := A.D.parLine with hL
  have hGo : IsOpen (A.D.fillOpen (P.J 0) A.o A.hβ ∩ A.V.W) := (A.D.fillBase (P.J 0) A.o A.hβ).isOpen.inter A.V.isOpen
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hGo _ ⟨he₀, hW₀⟩
  set B : Set (A.D.ParSp 0) := ball (L.proj 0 e₀) ρ with hBdef
  have hB : IsOpen B := isOpen_ball
  have hBd : B ⊆ A.D.fillDom := fun q hq => fillOpen_subset A.o A.hβ (hball hq).1
  have hdom : IsScDomain A.D.ParSp B := (relOpen_of_isOpen hB).isScDomain
  -- the filled sections over the ball
  have hft : ∀ t, IsScSmooth B (fill (J := P.J t) A.hβ (A.short t)) := fun t => (isScSmooth_fill A.hβ (A.short t)).of_subset hdom hBd
  have hg : IsScSmooth B (crossFill A.hβ (A.short 0) P.antiS) := (isScSmooth_crossFill A.hβ (A.short 0) P.antiS).of_subset hdom hBd
  have hfg : ∀ s : ℝ, IsScSmooth B fun p => fill (J := P.J 0) A.hβ (A.short 0) p + s • crossFill A.hβ (A.short 0) P.antiS p :=
    fun s => IsScSmooth.add hdom (hft 0) (IsScSmooth.const_smul hdom hg s)
  have hloc : ∀ t, ∀ q ∈ B, HasFilledEstimatesNear (E := A.D.ParSp) (F := A.D.Fu (P.J t)) (fill (J := P.J t) A.hβ (A.short t))
      A.D.finSub A.D.etaSub q := fun t q hq => h t q (hball hq).1 (hball hq).2
  have hfr : ∀ t, ∀ {x : A.D.ParSp 1} (hx : x ∈ A.D.ParSp.lvlSet B 1) (hs : x ∈ A.D.ParSp.smoothLvl 1),
      IsScFredholm (derivOpAt (hfg (P.χ t)) hx hs) ∧
        scIndex (derivOpAt (hfg (P.χ t)) hx hs) = scIndex (derivOpAt (hft t) hx hs) := fun t x hx hs =>
    isScFredholm_fill_add_crossFill A.hβ (A.short t) (A.short 0) (P.iso t 0) P.antiS (P.iso_map t) hB hBd (hft t) (hfg _) hx hs
      (isScFredholm_of_local hB (hft t) (hloc t) hx hs)
  -- the neighbourhood of `e₀`
  obtain ⟨N₀, n1, n2, n3, n4⟩ := A.exists_nhds_arcFill he₀
  let N : Set (A.D.ParSpT 0) := N₀ ∩ L.proj 0 ⁻¹' B
  have hN : IsOpen N := n1.inter (hB.preimage (L.proj 0).continuous)
  have hNB : ∀ x ∈ N, L.proj 0 x ∈ B := fun x hx => hx.2
  have hF : IsScSmooth N (familyFill A.hβ (A.short 0) P.antiS P.χ) :=
    (isScSmooth_familyFill A.hβ (A.short 0) P.antiS P.smooth_χ).of_subset (relOpen_of_isOpen hN).isScDomain fun x hx => hBd hx.2
  have hc : Differentiable ℝ P.χ := P.smooth_χ.differentiable (by simp)
  have hFf : ∀ x ∈ N, familyFill A.hβ (A.short 0) P.antiS P.χ x = fill (J := P.J 0) A.hβ (A.short 0) (L.proj 0 x) +
      P.χ (L.coord x) • crossFill A.hβ (A.short 0) P.antiS (L.proj 0 x) := fun _ _ => rfl
  have hps : ∀ {x : A.D.ParSpT 1}, x ∈ A.D.ParSpT.smoothLvl 1 → L.proj 1 x ∈ A.D.ParSp.smoothLvl 1 := fun {x} hs => by
    change A.D.ParSp.toBase 1 (L.proj 1 x) ∈ A.D.ParSp.smooth
    rw [L.proj.toBase_comm]
    exact L.proj.map_smooth (smooth_of_lvl hs)
  have hfam : ∀ {x : A.D.ParSpT 1} (hx : x ∈ A.D.ParSpT.lvlSet N 1) (hs : x ∈ A.D.ParSpT.smoothLvl 1),
      IsScFredholm (derivOpAt hF hx hs) ∧ scIndex (derivOpAt hF hx hs) =
        1 + scIndex (derivOpAt (hfg (P.χ (L.coord (A.D.ParSpT.toBase 1 x)))) (proj_mem_lvlSet L hNB hx) (hps hs)) := fun hx hs =>
    isScFredholm_family L hB (hft 0) hg hfg hN hNB hc hF hFf hx hs (proj_mem_lvlSet L hNB hx) (hps hs) (hfr _ _ _).1
  refine ⟨N, hN, ⟨n2, mem_ball_self hρ⟩, fun x hx => (hball hx.2).1, hF, fun e he heN => ?_⟩
  obtain ⟨k1, k2⟩ := n4 N hN inter_subset_left hF e he heN
  refine ⟨fun x hx hs => (hfam hx hs).1, fun x hx hs x' hx' hs' => ?_, k1, ?_, k2⟩
  · rw [(hfam hx hs).2, (hfam hx' hs').2]
    have hpre : IsPreconnected (range P.χ) := isPreconnected_range P.smooth_χ.continuous
    have e1 := scIndex_eq_of_family hB (hft 0) hg hfg hpre (proj_mem_lvlSet L hNB hx) (hps hs)
      (by rintro _ ⟨t, rfl⟩; exact (hfr t _ _).1) (mem_range_self (L.coord (A.D.ParSpT.toBase 1 x)))
      (mem_range_self (L.coord (A.D.ParSpT.toBase 1 x')))
    rw [e1, (hfr _ _ _).2, (hfr _ _ _).2, scIndex_eq_of_local hB (hft _) (hloc _) (convex_ball _ _)]
  · exact hasCompactLinearizations_family L hB (hft 0) hg hfg hN hNB hc hF hFf finSub_le_smooth (fun w hw => proj_mem_finSub hw)
      (fun w hw => ⟨(proj_mem_etaSub hw).2, (proj_mem_etaSub hw).1⟩) fun x _ =>
        hasCompactLinearizations_fill_add_crossFill A.hβ (A.short _) (A.short 0) (P.iso _ 0) P.antiS (P.iso_map _) hB hBd (hft _)
          (hfg _) (hasCompactLinearizations_of_local hB (hft _) (hloc _) finSub_le_smooth)

end PathChart

end GWMemoir.General

import SFT.Filler.SectionKernel

/-!
# The retraction with fixed parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.6.1 and 3.1.4.

The filled operator at a pair contains the splicing projection `π_v` at a fixed parameter `v = (r, c^x, c^y, m, ϑ)`, respectively `v = (a, w)`. The coretraction `liE` of `SectionPairs` has the same fixed points, but it changes `v` by the
average over the middle loop. Here is the retraction of `ker conOp` which belongs to `π_v`.

* `pjE`: `(P, h) ↦ (P, π_{r,P} h)` at a pair; `pjE_eq_self_iff`, `crE_pjE`: its fixed points and its image are the splicing core; `isScSmooth_pjE`.
* `kfix`: the map `((r, a, k), v) ↦ ((r, a, k'), v)`; `kfix_eq_self`; `kfix_mem_kcore`.
* **`exists_retraction_fix`**: inside any neighbourhood of the centre `kfix` is a tame sc-smooth retraction with image `R.U ∩ kcore`. `exists_retraction` gives the same for `kret`, so near the centre the two images are the same.
* `exists_retraction_fix_of`: for a retraction `R` with `R.retract = R.U ∩ kcore`, `R.U` relatively open: there is such a retraction with `R'.U ⊆ R.U` and `R'.retract = R'.U ∩ R.retract`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff)
open SFT.Fredholm (Ambient)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

/-! ## 1. One pair -/

/-- The splicing projection `(P, h) ↦ (P, π_{r,P} h)`, `(b, h) ↦ (b, π_a h)` at a pair, with fixed parameters. -/
def pjE (ρ : Fin X.B.top → ℝ) (α : FloorNode X.B → ℂ) : ∀ j : Pr X.B, El C.Λ (toRN (finrank ℝ E)) j → El C.Λ (toRN (finrank ℝ E)) j
  | .inl z, x => (x.1, ifProj (mem_kOrb C.Λ (toRN (finrank ℝ E)) z) X.hβ (kB C.Λ (toRN (finrank ℝ E)) z) (kk_ne C.Λ (toRN (finrank ℝ E)) z) (ρ (ifaceIdx X.hB z)) x.1 x.2)
  | .inr e, x => (x.1, ndProj X.hβ (α e) 0 x.2)

theorem pjE_eq_self_iff {ρ : Fin X.B.top → ℝ} {α : FloorNode X.B → ℂ} {j : Pr X.B} {x : El C.Λ (toRN (finrank ℝ E)) j} : pjE C ρ α j x = x ↔ crE C.Λ (toRN (finrank ℝ E)) X.hβ ρ α j x := by
  rcases j with z | e
  · exact ⟨fun h1 => (Prod.ext_iff.1 h1).2, fun h1 => Prod.ext rfl h1⟩
  · exact ⟨fun h1 => (Prod.ext_iff.1 h1).2, fun h1 => Prod.ext rfl h1⟩

section One

variable {ρ : Fin X.B.top → ℝ} {α : FloorNode X.B → ℂ} {j : Pr X.B} {x : El C.Λ (toRN (finrank ℝ E)) j}

/-- The gluing parameter does not change. -/
lemma glE_pjE : glE C.Λ (toRN (finrank ℝ E)) ρ α j (pjE C ρ α j x) = glE C.Λ (toRN (finrank ℝ E)) ρ α j x := by
  rcases j with z | e <;> rfl

/-- **The image lies in the splicing core.** -/
theorem crE_pjE (hρ : ∀ m, 0 ≤ ρ m) (hx : x ∈ dmE C.Λ (toRN (finrank ℝ E)) ρ α j) : crE C.Λ (toRN (finrank ℝ E)) X.hβ ρ α j (pjE C ρ α j x) := by
  rcases j with z | e
  · have hη := (kB C.Λ (toRN (finrank ℝ E)) z).η_pos
    exact congrArg (swapSc _ _ _ _ 0) ((shiftNeck (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) (kOrb C.Λ (toRN (finrank ℝ E)) z).T (kk_ne C.Λ (toRN (finrank ℝ E)) z)).projOp_idem
      (ℓ := 3) (by norm_num) X.hβ (p := ((ρ (ifaceIdx X.hB z), x.1), 0)) ⟨⟨hx.1, by rw [abs_zero]; exact hη⟩, hρ _⟩ 0 (unswapSc _ _ _ _ 0 x.2))
  · exact ndProj_idem X.hβ hx x.2

/-- Without gluing it is the identity. -/
theorem pjE_zero (z : IfacePair X.B) (hr : ρ (ifaceIdx X.hB z) = 0) (x : El C.Λ (toRN (finrank ℝ E)) (.inl z)) : pjE C ρ α (.inl z) x = x := by
  refine Prod.ext rfl ?_
  change ifProj _ _ _ _ (ρ (ifaceIdx X.hB z)) x.1 x.2 = x.2
  rw [hr]
  exact linVal_of_zero _ _ _ _ _ _ _

end One

/-- **It is sc-smooth**, `(ρ, α) = 0` included. -/
theorem isScSmooth_pjE {G : ScBanach} {U : Set (G 0)} (hU : IsScDomain G U) {ρ : G 0 → Fin X.B.top → ℝ} {α : G 0 → FloorNode X.B → ℂ} (hρ : IsScSmooth (E := G) (F := ScBanach.const (Fin X.B.top → ℝ)) U ρ)
    (hα : IsScSmooth (E := G) (F := ScBanach.const (FloorNode X.B → ℂ)) U α) {j : Pr X.B} {x : G 0 → El C.Λ (toRN (finrank ℝ E)) j} (hx : IsScSmooth (E := G) (F := elSc C.Λ (toRN (finrank ℝ E)) j) U x)
    (hd : ∀ g ∈ U, x g ∈ dmE C.Λ (toRN (finrank ℝ E)) (ρ g) (α g) j) : IsScSmooth (E := G) (F := elSc C.Λ (toRN (finrank ℝ E)) j) U fun g => pjE C (ρ g) (α g) j (x g) := by
  rcases j with z | e
  · have h1 := isScSmooth_coreIn C.Λ (toRN (finrank ℝ E)) z hU hρ hx
    have h2 := IsScSmooth.comp hU (isScDomain_univ _) ((fstSc (ScBanach.const (ℝ × W4)) (WeightedOrbit.sc (kOrb C.Λ (toRN (finrank ℝ E)) z))).isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)
    have h3 := IsScSmooth.comp hU (isScDomain_univ _) ((sndSc (ScBanach.const (ℝ × W4)) (WeightedOrbit.sc (kOrb C.Λ (toRN (finrank ℝ E)) z))).isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)
    have h4 : IsScSmooth (E := G) (F := ScBanach.const PPar) U fun g => ((ρ g (ifaceIdx X.hB z), (x g).1), (0 : ℝ)) :=
      isScSmooth_contDiff_comp hU h2 (g := fun q : ℝ × W4 => ((q, (0 : ℝ)) : PPar)) (contDiff_id.prodMk contDiff_const)
    have hη := (kB C.Λ (toRN (finrank ℝ E)) z).η_pos
    have h5 := isScSmooth_family_comp hU (shiftNeck (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) (kOrb C.Λ (toRN (finrank ℝ E)) z).T (kk_ne C.Λ (toRN (finrank ℝ E)) z)).isOpen_D
      (fun n => isScFam_linOp (h0 := (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos.le) (hmono := (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_mono) X.hβ (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z)
        (kk_ne C.Λ (toRN (finrank ℝ E)) z) (T := (kOrb C.Λ (toRN (finrank ℝ E)) z).T) (kOrb C.Λ (toRN (finrank ℝ E)) z).δ_pos n) h4 h3 fun g hg => ⟨(hd g hg).1, by change |(0 : ℝ)| < _; rw [abs_zero]; exact hη⟩
    exact IsScSmooth.scPair (F := ScBanach.const W4) hU (isScSmooth_parE z hU hx) h5
  · have h1 := IsScSmooth.comp hU (isScDomain_univ _) ((fstSc (ScBanach.const (ℝ × RN (finrank ℝ E))) (orbitSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _))).isScSmooth (isScDomain_univ _)) hx (mapsTo_univ _ _)
    have h2 := IsScSmooth.comp hU (isScDomain_univ _) ((sndSc (ScBanach.const (ℝ × RN (finrank ℝ E))) (orbitSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _))).isScSmooth (isScDomain_univ _)) hx (mapsTo_univ _ _)
    exact h1.scPair hU (isScSmooth_family_comp hU (ndNeck (finrank ℝ E)).isOpen_D (fun n => ((ndNeck (finrank ℝ E)).isScFam_projOp (by norm_num) X.hβ (δ.wt_pos none) n).sandwich (swapSc _ _ _ _) (unswapSc _ _ _ _))
      (isScSmooth_contDiff_comp hU hα (g := fun a : FloorNode X.B → ℂ => a e) (contDiff_apply _ _ _)) h2 fun x hx => mem_ball_zero_iff.2 (hd x hx))

/-! ## 2. All pairs -/

/-- **The retraction with fixed parameters** `((r, a, k), v) ↦ ((r, a, k'), v)`: the readings `h_j` of `k` are replaced by `π_a h_j`, at the same parameters `(c^x, c^y, m, ϑ)` and the same value at the node. The retraction `kret`
has the same fixed points, but it adds the average over the middle loop to these parameters. The filled operator `fillLvl` contains the projection at fixed parameters. -/
def kfix (p : (KSrc X 𝒜 h) 0) : (KSrc X 𝒜 h) 0 :=
  projK ((p.1.1, p.1.2.1, C.T.md (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) (kerIncl X 𝒜 h 0 p.1.2.2)), p.2)

theorem inclK_kfix (p : (KSrc X 𝒜 h) 0) : inclK (kfix C p) = ((p.1.1, p.1.2.1, C.T.md (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) (kerIncl X 𝒜 h 0 p.1.2.2)), p.2) :=
  inclK_projK ((conMap_md C.T X.anchorsOff X.K _ _).trans (conMap_kerIncl _))

theorem kfix_params (p : (KSrc X 𝒜 h) 0) : (kfix C p).1.1 = p.1.1 ∧ (kfix C p).1.2.1 = p.1.2.1 ∧ (kfix C p).2 = p.2 := ⟨rfl, rfl, rfl⟩

/-- It is the identity on the model. -/
theorem kfix_eq_self {p : (KSrc X 𝒜 h) 0} (hp : p ∈ C.kcore) : kfix C p = p := by
  have h1 : (fun j => pjE C p.1.1 p.1.2.1 j (C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2))) = fun j => C.T.rd j (kerIncl X 𝒜 h 0 p.1.2.2) := funext fun j => (pjE_eq_self_iff C).2 (hp.2 j)
  rw [kfix, h1, C.T.md_self]
  exact projK_inclK p

/-- **The image lies in the model.** -/
theorem kfix_mem_kcore {p : (KSrc X 𝒜 h) 0} (hp : p ∈ kquad X 𝒜 h) (hd : ∀ j, C.T.rd j (inclK p).1.2.2 ∈ dmE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j)
    (hs : ∀ j, glE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j (C.T.rd j (inclK p).1.2.2) ≠ 0 → C.T.s₁ ≤ glLength (glE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j (C.T.rd j (inclK p).1.2.2)) / 2 - 1)
    (hd' : ∀ j, C.T.rd j (inclK (kfix C p)).1.2.2 ∈ dmE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j) : kfix C p ∈ C.kcore := by
  refine C.mem_kcore_iff.2 ?_
  rw [inclK_kfix] at hd' ⊢
  refine ⟨hp, fun j => ?_, (conMap_md C.T X.anchorsOff X.K _ _).trans (conMap_kerIncl _)⟩
  refine crE_local X.hβ hp (x := pjE C p.1.1 p.1.2.1 j (C.T.rd j (inclK p).1.2.2)) (hd' j) (fun z e => ?_) (zero_le_one.trans C.T.one_le) (by rw [glE_pjE]; exact hs j) (fun b q hq => C.T.hlf_md _ _ j b hq) (crE_pjE C hp (hd j))
  subst e
  exact (C.T.rd_par z _).trans (congrFun (congrArg Prod.fst (C.T.par_md _ _)) z)

/-- **The retraction onto the model with fixed parameters.** Inside any neighbourhood `𝒰'` of the centre there is a tame sc-smooth retraction `R` with values `kfix p`, defined on a relatively open subset of the partial
quadrant `{r ≥ 0}`; its image is the set of the points of its domain with `π_a k_z = k_z` at all pairs. -/
theorem exists_retraction_fix {𝒰' : Set ((KSrc X 𝒜 h) 0)} (h𝒰 : 𝒰' ∈ 𝓝 (kcen X 𝒜 h)) :
    ∃ (R : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)) (W : Set ((KSrc X 𝒜 h) 0)), IsOpen W ∧ R.U = W ∩ kquad X 𝒜 h ∧ kcen X 𝒜 h ∈ W ∧ W ⊆ 𝒰' ∧ (∀ p, R p = kfix C p) ∧
      (∀ p, (R p).1.1 = p.1.1 ∧ (R p).1.2.1 = p.1.2.1 ∧ (R p).2 = p.2) ∧ kcen X 𝒜 h ∈ R.retract ∧ R.retract = R.U ∩ C.kcore ∧ R.IsTame := by
  obtain ⟨ρ₀, r0, -⟩ := C.T.exists_kv C.M
  have ht : Tendsto (fun p : (KSrc X 𝒜 h) 0 => (inclK p).1) (𝓝[kquad X 𝒜 h] (kcen X 𝒜 h)) (𝓝[srcQ 𝒜 h] (srcCen X.v₀ 𝒜 h)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, by filter_upwards [self_mem_nhdsWithin] with p hp; exact hp⟩
    have h1 := (continuous_fst.comp continuous_inclK).tendsto (kcen X 𝒜 h)
    have h2 : (Prod.fst ∘ inclK) (kcen X 𝒜 h) = srcCen X.v₀ 𝒜 h := congrArg Prod.fst (inclK_kcen C)
    rw [h2] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hev := ht.eventually (C.T.eventually_isSmall X.hβ C.M X.h₀ r0 one_pos)
  obtain ⟨W₀, w1, w2, w3⟩ := _root_.mem_nhds_iff.1 (inter_mem h𝒰 (eventually_nhdsWithin_iff.1 hev))
  have hd : ∀ p ∈ W₀ ∩ kquad X 𝒜 h, ∀ j, C.T.rd j (inclK p).1.2.2 ∈ dmE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j := fun p hp => ((w1 hp.1).2 hp.2).dom.1.1.1.2
  have hcr : ∀ p ∈ W₀ ∩ kquad X 𝒜 h, kfix C p ∈ W₀ → kfix C p ∈ C.kcore := fun p hp hp' => by
    have h3 : kfix C p ∈ W₀ ∩ kquad X 𝒜 h := ⟨hp', hp.2⟩
    exact kfix_mem_kcore C hp.2 (hd p hp) ((w1 hp.1).2 hp.2).long (hd _ h3)
  have hfix : ∀ p ∈ W₀ ∩ kquad X 𝒜 h, p ∈ C.kcore → kfix C p = p := fun p _ hp' => kfix_eq_self C hp'
  have hU₀ := (isRelOpen_kquad w2).isScDomain
  have hsm : IsScSmooth (E := KSrc X 𝒜 h) (F := KSrc X 𝒜 h) (W₀ ∩ kquad X 𝒜 h) (kfix C) := by
    have s0 : IsScSmooth (E := KSrc X 𝒜 h) (F := PSrc X 𝒜 h) (W₀ ∩ kquad X 𝒜 h) inclK := isScSmooth_inclK.of_subset hU₀ (subset_univ _)
    have s1 : IsScSmooth (E := KSrc X 𝒜 h) (F := Src 𝒜 h) (W₀ ∩ kquad X 𝒜 h) fun p => (inclK p).1 := IsScSmooth.comp hU₀ (isScDomain_univ _) ((fstSc _ _).isScSmooth (isScDomain_univ _)) s0 (mapsTo_univ _ _)
    have s2 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const X.𝓕.DefPar) (W₀ ∩ kquad X 𝒜 h) fun p => p.2 := (sndSc _ _).isScSmooth hU₀
    have s3 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (Fin X.B.top → ℝ)) (W₀ ∩ kquad X 𝒜 h) fun p => (inclK p).1.1 := IsScSmooth.comp hU₀ (isScDomain_univ _) isScSmooth_srcR s1 (mapsTo_univ _ _)
    have s4 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (FloorNode X.B → ℂ)) (W₀ ∩ kquad X 𝒜 h) fun p => (inclK p).1.2.1 := IsScSmooth.comp (f := fun p => (inclK p).1) (g := fun x : (Src 𝒜 h) 0 => x.2.1) hU₀ (isScDomain_univ _) isScSmooth_srcA s1 (mapsTo_univ _ _)
    have s5 : IsScSmooth (E := KSrc X 𝒜 h) (F := SecSp 𝒜 h) (W₀ ∩ kquad X 𝒜 h) fun p => (inclK p).1.2.2 := IsScSmooth.comp (f := fun p => (inclK p).1) (g := fun x : (Src 𝒜 h) 0 => x.2.2) hU₀ (isScDomain_univ _) isScSmooth_srcS s1 (mapsTo_univ _ _)
    have s6 := C.T.smooth_md hU₀ (fun j => isScSmooth_pjE C hU₀ s3 s4 (C.T.smooth_rd_comp hU₀ s5 j) fun p hp => hd p hp j) s5
    exact IsScSmooth.comp hU₀ (isScDomain_univ _) isScSmooth_projK ((s3.scPair hU₀ (s4.scPair hU₀ s6)).scPair hU₀ s2) (mapsTo_univ _ _)
  obtain ⟨u, s1, s2⟩ := continuousOn_iff'.1 ((hsm 1).isSc0.continuousOn_base) W₀ w2
  have hrc : kfix C (kcen X 𝒜 h) = kcen X 𝒜 h := by
    refine kfix_eq_self C (C.projK_mem_kcore C.cen_mem_core)
  have hq : kcen X 𝒜 h ∈ kquad X 𝒜 h := fun _ => le_rfl
  have k0 : kcen X 𝒜 h ∈ (kfix C) ⁻¹' W₀ ∩ (W₀ ∩ kquad X 𝒜 h) := ⟨by change kfix C _ ∈ W₀; rw [hrc]; exact w3, w3, hq⟩
  have k1 : kcen X 𝒜 h ∈ u ∩ W₀ := ⟨(s2.subset k0).1, w3⟩
  have k2 : ∀ p, p ∈ (u ∩ W₀) ∩ kquad X 𝒜 h ↔ kfix C p ∈ W₀ ∧ p ∈ W₀ ∩ kquad X 𝒜 h := fun p =>
    ⟨fun hp => ⟨(s2.symm.subset (show p ∈ u ∩ (W₀ ∩ kquad X 𝒜 h) from ⟨hp.1.1, hp.1.2, hp.2⟩)).1, hp.1.2, hp.2⟩, fun hp => ⟨⟨(s2.subset (show p ∈ (kfix C) ⁻¹' W₀ ∩ (W₀ ∩ kquad X 𝒜 h) from hp)).1, hp.2.1⟩, hp.2.2⟩⟩
  have k3 : ∀ p ∈ (u ∩ W₀) ∩ kquad X 𝒜 h, kfix C (kfix C p) = kfix C p := fun p hp => by
    obtain ⟨a1, a2⟩ := (k2 p).1 hp
    exact hfix _ ⟨a1, a2.2⟩ (hcr p a2 a1)
  have k4 := isRelOpen_kquad (s1.inter w2)
  let R : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h) :=
    { U := (u ∩ W₀) ∩ kquad X 𝒜 h
      toFun := kfix C
      relOpen := k4
      mapsTo := fun p hp => (k2 _).2 ⟨by rw [k3 p hp]; exact ((k2 p).1 hp).1, ((k2 p).1 hp).1, hp.2⟩
      isScSmooth := hsm.of_subset k4.isScDomain fun p hp => ((k2 p).1 hp).2
      idem := k3 }
  refine ⟨R, u ∩ W₀, s1.inter w2, rfl, k1, fun p hp => (w1 hp.2).1, fun _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩, ⟨kcen X 𝒜 h, ⟨k1, hq⟩, hrc⟩, ?_, (isTameWith_of_coord R fun _ _ => rfl).isTame quadrant_assoc⟩
  ext p
  constructor
  · rintro ⟨p', hp', rfl⟩
    exact ⟨R.mapsTo hp', hcr p' ((k2 p').1 hp').2 ((k2 p').1 hp').1⟩
  · intro hp
    exact ⟨p, hp.1, hfix p ((k2 p).1 hp.1).2 hp.2⟩

/-- The same inside the domain of a retraction onto the model, for example the one of `exists_bundle_hat`. -/
theorem exists_retraction_fix_of (R : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h)) (hR : R.retract = R.U ∩ C.kcore) (hc : kcen X 𝒜 h ∈ R.retract) :
    ∃ R' : ScRetraction (KSrc X 𝒜 h) (kquad X 𝒜 h), R'.U ⊆ R.U ∧ (∀ p, R' p = kfix C p) ∧ kcen X 𝒜 h ∈ R'.retract ∧ R'.retract = R'.U ∩ R.retract ∧ R'.IsTame := by
  obtain ⟨-, O, hO, e⟩ := R.relOpen
  have h1 : kcen X 𝒜 h ∈ O ∩ kquad X 𝒜 h := e ▸ (hR ▸ hc).1
  obtain ⟨R', W, -, a2, -, a4, a5, -, a7, a8, a9⟩ := exists_retraction_fix C (hO.mem_nhds h1.1)
  have h2 : R'.U ⊆ R.U := fun p hp => by rw [a2] at hp; rw [e]; exact ⟨a4 hp.1, hp.2⟩
  refine ⟨R', h2, a5, a7, ?_, a9⟩
  rw [a8, hR, ← inter_assoc, inter_eq_left.2 h2]

end SFT.Filler

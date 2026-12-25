import SFT.Filler.SectionRead

/-!
# Sections along a building with given maps at the pairs

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 8.3 and 11.3; *Polyfold and SFT Notes II* (arXiv 1808.04939), Proposition 3.9 and Theorem 3.20.

A section along the building can be changed so that its readings in the charts `κ_j` at the pairs are given maps for `s ≥ s₁`, without a change off the discs, and sc-smoothly in all data. With the
readings and this operation the coretraction in the charts at the pairs is defined on the sections.

* `remE`, `exists_extE`: the weighted part of an element at a pair, and its extension by zero from the two ends.
* **`SecSplice`**: the readings `rd j` and the changed section `md x ξ`: in the discs at the pair `j` it is `ξ + β(s) L_j (x_j - rd j ξ)`, with the inverse `L_j` of `Dκ_j`.
* **`exists_secSplice`**.
* `SecSplice.hlf_md`: for `s ≥ s₁` the readings of `md x ξ` are the maps `x_j`.
* `SecSplice.tot_md_eq`, `md_self`: no change where the readings of `ξ` are the given maps.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (fstSc sndSc expProfile glLength glTwist IsCutoff HalfP HalfN)
open SFT.Fredholm (Ambient tanMap)

local notation "β₀" => Real.smoothTransition
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Finite I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J}
  {𝔅 : BuildingDisks B} {L : BaseLoops B N} {hB : B.IsBuilding 3 (δ.δ 0).δ} {v₀ : (ZSp δ hB N) 0}
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {P : Finset (NodedSurface.sigma Y).S}
  {κ : (NodedSurface.sigma Y).S → OpenPartialHomeomorph Q F} [inst : Fintype (FreePunct B)] {S : SectionChart E (endSystem δ hB) P (emC L) B.u κ} {D : ParField 𝔅 S v₀}
  {Λ : PairLink D} {d : ℕ} {c : F ≃L[ℝ] RN d} {𝒜 : Ambient J (emC L)} {h : (endSystem δ hB).IsSmoothCylMap J.Jtilde B.a B.u}

/-! ## 1. Extension from the ends -/

/-- The part of the map without the standard map. -/
def remE : ∀ j : Pr B, Bool → El Λ c j → ℝ × ℝ → Tgt d
  | .inl _, false, x => fun p => valP x.2 (upP p)
  | .inl _, true, x => fun p => valN x.2 (dnP p)
  | .inr _, false, x => nodeX x.1 x.2
  | .inr _, true, x => nodeY x.1 x.2

lemma hlf_iface (z : IfacePair B) (b : Bool) (x : El Λ c (.inl z)) (p : ℝ × ℝ) : hlf Λ c (.inl z) b x p = kStd Λ c z b x.1 p + remE (.inl z) b x p := by cases b <;> rfl

lemma hlf_node (e : FloorNode B) (b : Bool) (x : El Λ c (.inr e)) (p : ℝ × ℝ) : hlf Λ c (.inr e) b x p = remE (.inr e) b x p := by cases b <;> rfl

lemma remE_sub (j : Pr B) (b : Bool) (x x' : El Λ c j) (p : ℝ × ℝ) : remE j b (x - x') p = remE j b x p - remE j b x' p := by
  rcases j with z | e <;> cases b
  · exact valP_sub_sc _ _ _
  · exact valN_sub_sc _ _ _
  · refine (congrArg₂ (· + ·) rfl (valP_sub_sc _ _ _)).trans ?_
    change x.1 - x'.1 + _ = x.1 + _ - (x'.1 + _); abel
  · refine (congrArg₂ (· + ·) rfl (valN_sub_sc _ _ _)).trans ?_
    change x.1 - x'.1 + _ = x.1 + _ - (x'.1 + _); abel

variable (Λ c) in
/-- **Extension by zero from the two ends.** -/
theorem exists_extE (j : Pr B) : ∃ T : ScOperator (elSc Λ c j) ((endSystem δ hB).sp (Tgt d) 3 (Nat.le_succ 2)), ∀ x,
    (∀ b, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (endSystem δ hB).ev (Tgt d) (Nat.le_succ 2) 0 ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) (T 0 x) = β₀ p.1 • remE j b x p) ∧
      ∀ q, (∀ b, q ∉ 𝔅.disc (pairPt (j, b))) → (endSystem δ hB).ev (Tgt d) (Nat.le_succ 2) 0 q (T 0 x) = 0 := by
  rcases j with z | e
  · have m1 := (mem_pts_iff hB).2 (Or.inl (iface_punct z).1)
    have m2 := (mem_pts_iff hB).2 (Or.inl (iface_punct z).2)
    obtain ⟨T, hT⟩ := exists_pairExt (N := d) (𝔅.isDisk hB m1) (𝔅.isDisk hB m2) m1 m2
      (disc_disjoint 𝔅 hB (q := (.inl z, false)) (q' := (.inl z, true)) (by simp)) (w := (kOrb Λ c z).δ) (kOrb Λ c z).δ_pos.le (kOrb Λ c z).δ_mono
      (fun m => rfl) (fun m => (congrArg (δ.δ m).δ (hB.orbit_iface _ _ z.2))) (Nat.le_succ 2)
    refine ⟨T.comp (sndSc (ScBanach.const W4) (WeightedOrbit.sc (kOrb Λ c z))), fun x => ⟨fun b p hp => ?_, fun q hq => (hT x.2).2 q (Or.inl (hq false)) (Or.inl (hq true))⟩⟩
    cases b
    · exact ((hT x.2).1 p hp).1
    · exact ((hT x.2).1 p hp).2
  · have hD : s(nodeL e, nodeR e) ∈ (endSystem δ hB).D := ⟨node_mem e, fun z hz => by rw [node_mk] at hz; exact e.2.2 z hz⟩
    obtain ⟨T, hT⟩ := exists_nodeExt (N := d) (𝔅.isDisk hB ((endSystem δ hB).mem_pts_left hD)) (𝔅.isDisk hB ((endSystem δ hB).mem_pts_right hD)) hD
      (disc_disjoint 𝔅 hB (q := (.inr e, false)) (q' := (.inr e, true)) (by simp)) (w := δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)
      (fun m => (congrArg (δ.δ m).δ ((hB.orbit_none _).2 (nodeL_notMem e))).symm) (fun m => (congrArg (δ.δ m).δ ((hB.orbit_none _).2 (nodeR_notMem e))).symm) (Nat.le_succ 2)
    refine ⟨T, fun x => ⟨fun b p hp => ?_, fun q hq => (hT x.1 x.2).2.2.2 q (hq false) (hq true)⟩⟩
    cases b
    · exact ((hT x.1 x.2).1 p hp).1
    · exact ((hT x.1 x.2).1 p hp).2

/-! ## 2. The changed sections -/

variable (Λ c 𝒜 h) in
/-- **The readings at the pairs, and the sections with given readings.** -/
structure SecSplice where
  s₁ : ℝ
  one_le : 1 ≤ s₁
  /-- near the points of the pairs the values are in the sets of `PairLink`, and `χ` is constant -/
  near : ∀ q, ∀ p : ℝ × ℝ, s₁ ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart (pairPt q)) p ∉ B.punct ∧ B.u ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt q)) p) ∈ Λ.K' q ∧
    S.χ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt q)) p) = S.χ (pairPt q)
  /-- the readings -/
  rd : ∀ j, (SecSp 𝒜 h) 0 → El Λ c j
  smooth_rd : ∀ j, IsScSmooth (E := SecSp 𝒜 h) (F := elSc Λ c j) univ (rd j)
  rd_par : ∀ z ξ, (show El Λ c (.inl z) from rd (.inl z) ξ).1 = (SecSp.par ξ).1 z
  hlf_rd : ∀ j b ξ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 →
    hlf Λ c j b (rd j ξ) p = kn Λ c j ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) (SecSp.tot D ξ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p))
  /-- the changed section -/
  md : (∀ j, El Λ c j) → (SecSp 𝒜 h) 0 → (SecSp 𝒜 h) 0
  smooth_md : ∀ {G : ScBanach} {U : Set (G 0)} (_ : IsScDomain G U) {x : ∀ j, G 0 → El Λ c j} {f : G 0 → (SecSp 𝒜 h) 0}, (∀ j, IsScSmooth (E := G) (F := elSc Λ c j) U (x j)) →
    IsScSmooth (E := G) (F := SecSp 𝒜 h) U f → IsScSmooth (E := G) (F := SecSp 𝒜 h) U fun g => md (fun j => x j g) (f g)
  par_md : ∀ x ξ, SecSp.par (md x ξ) = (fun z => (x (.inl z)).1, (SecSp.par ξ).2)
  tot_md : ∀ x ξ j b, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p ∉ B.punct →
    SecSp.tot D (md x ξ) ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) = SecSp.tot D ξ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) +
      β₀ p.1 • kL Λ c 𝒜 j ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) (hlf Λ c j b (x j) p - hlf Λ c j b (rd j ξ) p)
  tot_md_off : ∀ x ξ, ∀ y ∉ B.punct, (∀ q, y ∉ 𝔅.disc (pairPt (B := B) q)) → SecSp.tot D (md x ξ) y = SecSp.tot D ξ y

lemma isScSmooth_parE (z : IfacePair B) {G : ScBanach} {U : Set (G 0)} (hU : IsScDomain G U) {f : G 0 → El Λ c (.inl z)} (hf : IsScSmooth (E := G) (F := elSc Λ c (.inl z)) U f) :
    IsScSmooth (E := G) (F := ScBanach.const W4) U fun g => (f g).1 :=
  IsScSmooth.comp hU (isScDomain_univ _) ((fstSc (ScBanach.const W4) (WeightedOrbit.sc (kOrb Λ c z))).isScSmooth (isScDomain_univ _)) hf (mapsTo_univ _ _)

variable (Λ c 𝒜 h) in
/-- **Existence.** -/
theorem exists_secSplice (h₀ : IsCenter 𝔅 L v₀) (hs : ZSp.rest v₀ ∈ ((endSystem δ hB).sp (ℝ × RN N) 3 (Nat.le_succ 2)).smooth) : Nonempty (SecSplice Λ c 𝒜 h) := by
  classical
  obtain rfl : inst = hB.fintypeFree := Subsingleton.elim _ _
  let _ := hB.fintypeFree
  have h2 : 2 ≤ 3 := Nat.le_succ 2
  have hM := isMatched_mapBundle 𝒜 h
  -- the readings
  have key : ∀ j : Pr B, ∃ rd : (SecSp 𝒜 h) 0 → El Λ c j, IsScSmooth (E := SecSp 𝒜 h) (F := elSc Λ c j) univ rd ∧
      (∀ z, ∀ e : j = .inl z, ∀ ξ, (show El Λ c (.inl z) from e ▸ rd ξ).1 = (SecSp.par ξ).1 z) ∧ ∃ s₁ : ℝ, 1 ≤ s₁ ∧ ∀ b ξ, ∀ p : ℝ × ℝ, s₁ ≤ p.1 →
        hlf Λ c j b (rd ξ) p = kn Λ c j ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) (SecSp.tot D ξ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p)) := by
    rintro (z | e)
    · obtain ⟨rd, h1, h2, h3⟩ := exists_ifRead (𝒜 := 𝒜) (h := h) Λ c h₀ hs z
      exact ⟨rd, h1, fun z' e ξ => by obtain rfl := Sum.inl.inj e; exact h2 ξ, h3⟩
    · obtain ⟨rd, h1, h2⟩ := exists_ndRead (𝒜 := 𝒜) (h := h) Λ c h₀ hs e
      exact ⟨rd, h1, fun z' e ξ => by simp at e, 1, le_rfl, fun b ξ p hp => h2 b ξ p (by linarith)⟩
  choose rd r1 r2 sr r3 r4 using key
  have hptP : ∀ q : Pr B × Bool, pairPt q ∈ P := fun q => S.sub _ ((mem_pts_iff hB).2 (pairPt_mem q))
  choose sn hsn using fun q : Pr B × Bool => (chart_hol (𝔅 := 𝔅) (pairPt q)).exists_polar_mem ((hB.eventually_punct (pairPt q)).and
    ((eventually_nhdsWithin_of_eventually_nhds (Λ.near q)).and (eventually_nhdsWithin_of_eventually_nhds (S.χ_const _ (hptP q)))))
  let _ := Fintype.ofFinite (Pr B)
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℝ, 1 ≤ s₁ ∧ (∀ j, sr j ≤ s₁) ∧ ∀ q, sn q ≤ s₁ := by
    refine ⟨1 + (∑ j, |sr j| + ∑ q, |sn q|), ?_, fun j => ?_, fun q => ?_⟩
    · have h3 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (sr j)
      have h4 := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => abs_nonneg (sn q)
      linarith
    · have h3 := Finset.single_le_sum (fun j _ => abs_nonneg (sr j)) (Finset.mem_univ j)
      have h4 := Finset.sum_nonneg fun q (_ : q ∈ Finset.univ) => abs_nonneg (sn q)
      linarith [le_abs_self (sr j)]
    · have h3 := Finset.single_le_sum (fun q _ => abs_nonneg (sn q)) (Finset.mem_univ q)
      have h4 := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (sr j)
      linarith [le_abs_self (sn q)]
  -- the extensions
  choose T hT using fun j : Pr B => exists_extE Λ c j
  let Mq : Pr B → (Fin N → ℝ) → Tgt d →L[ℝ] ℝ × (Fin N → ℝ) := fun j q => (ContinuousLinearMap.fst ℝ ℝ (RN d)).prod ((Λ.Θ' j q).comp (c.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ ℝ (RN d))))
  have hMq : ∀ j, ContDiff ℝ ∞ (Mq j) := fun j => contDiff_clm_apply_iff.2 fun w => contDiff_const.prodMk ((Λ.smooth_Θ' j).clm_apply contDiff_const)
  choose M hMs hMv using fun j : Pr B => exists_mulOp (δ := δ) (𝔅 := 𝔅) (v₀ := v₀) h₀ hs (hMq j)
  obtain ⟨Tp, hTp⟩ := exists_toSec hM h2
  let md : (∀ j, El Λ c j) → (SecSp 𝒜 h) 0 → (SecSp 𝒜 h) 0 := fun x ξ =>
    SecSp.mk (fun z => (x (.inl z)).1, (SecSp.par ξ).2) (SecSp.sect ξ + ∑ j, Tp 0 (M j (T j 0 (x j - rd j ξ))))
  have hval : ∀ x ξ, ∀ y ∉ B.punct, SecSp.val (md x ξ) y = SecSp.val ξ y + ∑ j, kL Λ c 𝒜 j y ((endSystem δ hB).ev (Tgt d) h2 0 y (T j 0 (x j - rd j ξ))) := fun x ξ y hy => by
    change sev hM h2 0 y (_ + _) = _
    rw [map_add, map_sum]
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [hTp, hMv _ _ y hy]
    change 𝒜.aP _ _ = _
    rw [Ambient.aP, SFT.idProd_apply]; rfl
  have hk0 : ∀ j y, kL Λ c 𝒜 j y 0 = 0 := fun j y => by have := kL_smul Λ c 𝒜 j y 0 0; rwa [zero_smul, zero_smul] at this
  have hpar : ∀ x ξ, SecSp.par (md x ξ) = (fun z => (x (.inl z)).1, (SecSp.par ξ).2) := fun x ξ => rfl
  refine ⟨⟨s₁, hs₁.1, fun q p hp => ?_, rd, r1, fun z ξ => r2 (.inl z) z rfl ξ, fun j b ξ p hp => r4 j b ξ p ((hs₁.2.1 j).trans hp), md, ?_, hpar, fun x ξ j b p hp hy => ?_, fun x ξ y hy hyd => ?_⟩⟩
  · obtain ⟨-, h3, h4, h5⟩ := hsn q p ((hs₁.2.2 q).trans hp)
    exact ⟨h3.1, h4 h3.1, h5⟩
  · intro G U hU x f hx hf
    have hp1 : IsScSmooth (E := SecSp 𝒜 h) (F := ScBanach.const (NPar B)) univ SecSp.par := (ScBanach.prodFstOp (ScBanach.const (NPar B)) (sec hM 3 h2)).isScSmooth (isScDomain_univ _)
    have hp2 : IsScSmooth (E := SecSp 𝒜 h) (F := sec hM 3 h2) univ SecSp.sect := (ScBanach.prodSndOp (ScBanach.const (NPar B)) (sec hM 3 h2)).isScSmooth (isScDomain_univ _)
    have op : ∀ {G₁ G₂ : ScBanach} {g : G₁ 0 → G₂ 0} (_ : IsScSmooth (E := G₁) (F := G₂) univ g) {f : G 0 → G₁ 0}, IsScSmooth (E := G) (F := G₁) U f →
      IsScSmooth (E := G) (F := G₂) U fun p => g (f p) := fun hg _ hf => IsScSmooth.comp hU (isScDomain_univ _) hg hf (mapsTo_univ _ _)
    have op' : ∀ {G₁ G₂ : ScBanach} (A : ScOperator G₁ G₂), IsScSmooth (E := G₁) (F := G₂) univ (A 0) := fun A => A.isScSmooth (isScDomain_univ _)
    have k9 : IsScSmooth (E := G) (F := ScBanach.const (NPar B)) U fun g => ((fun z => (x (.inl z) g).1, (SecSp.par (f g)).2) : NPar B) := by
      have k1 : IsScSmooth (E := G) (F := ScBanach.const (NPar B)) U fun g => ((0, (SecSp.par (f g)).2) : NPar B) :=
        isScSmooth_contDiff_comp hU (op hp1 hf) (g := fun m : NPar B => ((0, m.2) : NPar B)) (contDiff_const.prodMk contDiff_snd)
      have k2 : ∀ z, IsScSmooth (E := G) (F := ScBanach.const (NPar B)) U fun g => ((Pi.single z (x (.inl z) g).1, 0) : NPar B) := fun z =>
        isScSmooth_contDiff_comp hU (isScSmooth_parE z hU (hx (.inl z))) (g := fun q : W4 => ((Pi.single z q, 0) : NPar B))
          ((ContinuousLinearMap.single ℝ (fun _ : IfacePair B => W4) z).contDiff.prodMk contDiff_const)
      refine IsScSmooth.congr hU (fun g _ => ?_) (k1.add hU (IsScSmooth.finsetSum hU Finset.univ fun z _ => k2 z))
      refine Prod.ext ?_ ?_
      · funext z
        rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
        refine (Eq.trans ?_ ((Finset.sum_pi_single z (fun z => (x (.inl z) g).1) Finset.univ).trans (if_pos (Finset.mem_univ _))))
        exact zero_add _
      · rw [Prod.snd_add, Prod.snd_sum, Finset.sum_const_zero, add_zero]
    exact k9.scPair hU ((op hp2 hf).add hU (IsScSmooth.finsetSum hU Finset.univ fun j _ => op (op' Tp) (op (hMs j) (op (op' (T j)) ((hx j).sub hU (op (r1 j) hf))))))
  · have hyd : (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p ∈ 𝔅.disc (pairPt (j, b)) := polar_mem_disc _ hp
    have h3 : SecSp.val (md x ξ) ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) = SecSp.val ξ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) +
        β₀ p.1 • kL Λ c 𝒜 j ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) (remE j b (x j) p - remE j b (rd j ξ) p) := by
      rw [hval x ξ _ hy, Finset.sum_eq_single j (fun j' _ hj => ?_) fun h => absurd (Finset.mem_univ _) h, ((hT j _).1 b p hp), kL_smul, remE_sub]
      rw [(hT j' _).2 _ fun b' h' => Set.disjoint_left.1 (disc_disjoint 𝔅 hB (q := (j, b)) (q' := (j', b')) fun e => hj (congrArg Prod.fst e).symm) hyd h', hk0]
    rcases j with z | e
    · have h4 := fld_sub (Λ := Λ) (c := c) 𝒜 z b (SecSp.par ξ) (SecSp.par (md x ξ)) hp
      rw [sub_eq_iff_eq_add] at h4
      rw [SecSp.tot, SecSp.tot, h3, h4, hlf_iface, hlf_iface, show (rd (.inl z) ξ).1 = (SecSp.par ξ).1 z from r2 (.inl z) z rfl ξ,
        show kStd Λ c z b (x (.inl z)).1 p + remE (.inl z) b (x (.inl z)) p - (kStd Λ c z b ((SecSp.par ξ).1 z) p + remE (.inl z) b (rd (.inl z) ξ) p) =
          (kStd Λ c z b ((SecSp.par (md x ξ)).1 z) p - kStd Λ c z b ((SecSp.par ξ).1 z) p) + (remE (.inl z) b (x (.inl z)) p - remE (.inl z) b (rd (.inl z) ξ) p) from by
          rw [hpar]; abel, kL_add, smul_add]
      abel
    · rw [SecSp.tot, SecSp.tot, h3, fld_node e b _ hyd, fld_node e b _ hyd, hlf_node, hlf_node, zero_add, zero_add]
  · have h3 : SecSp.val (md x ξ) y = SecSp.val ξ y := by
      rw [hval x ξ y hy, Finset.sum_eq_zero fun j _ => ?_, add_zero]
      rw [(hT j _).2 _ fun b' => hyd _, hk0]
    rw [SecSp.tot, SecSp.tot, h3]
    refine congrArg₂ (· + ·) ?_ rfl
    rcases pt_cases (𝔅 := 𝔅) y with h5 | ⟨e, rfl | ⟨p, hp, rfl⟩⟩
    · rw [D.fld_off 𝒜 _ h5, D.fld_off 𝒜 _ h5]
    · exact absurd e.pt_mem hy
    · rcases e with z | z | z
      · exact absurd (polar_mem_disc _ hp) (hyd (.inl z, false))
      · exact absurd (polar_mem_disc _ hp) (hyd (.inl z, true))
      · rw [D.fld_polar 𝒜 _ _ hp, D.fld_polar 𝒜 _ _ hp]; rfl

namespace SecSplice

variable (T : SecSplice Λ c 𝒜 h) (x : ∀ j, El Λ c j) (ξ : (SecSp 𝒜 h) 0)

lemma β_one {p : ℝ × ℝ} (hp : T.s₁ ≤ p.1) : β₀ p.1 = 1 := Real.smoothTransition.one_of_one_le (T.one_le.trans hp)

include T in
lemma nonneg {p : ℝ × ℝ} (hp : T.s₁ ≤ p.1) : 0 ≤ p.1 := by linarith [T.one_le]

/-- **For `s ≥ s₁` the readings of the changed section are the given maps.** -/
theorem hlf_md (j : Pr B) (b : Bool) {p : ℝ × ℝ} (hp : T.s₁ ≤ p.1) : hlf Λ c j b (T.rd j (T.md x ξ)) p = hlf Λ c j b (x j) p := by
  obtain ⟨h1, h2, -⟩ := T.near (j, b) p hp
  rw [T.hlf_rd j b _ p hp, T.tot_md x ξ j b p (T.nonneg hp) h1, β_one T hp, one_smul, kn_add_kL (Λ.sub _ h2), ← T.hlf_rd j b _ p hp]
  exact add_sub_cancel _ _

/-- The section does not change where the readings are the given maps. -/
theorem tot_md_eq (j : Pr B) (b : Bool) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hy : (NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p ∉ B.punct) (e : hlf Λ c j b (x j) p = hlf Λ c j b (T.rd j ξ) p) :
    SecSp.tot D (T.md x ξ) ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) = SecSp.tot D ξ ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) := by
  have h1 : kL Λ c 𝒜 j ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) 0 = 0 := by
    have := kL_smul Λ c 𝒜 j ((NodedSurface.sigma Y).polar (𝔅.chart (pairPt (j, b))) p) 0 0; rwa [zero_smul, zero_smul] at this
  rw [T.tot_md x ξ j b p hp hy, e, sub_self, h1, smul_zero, add_zero]

end SecSplice

/-! ## 3. Equality of sections -/

/-- **Two sections with the same parameters are equal, if the fields `E_n + h` are equal off the punctures and the nodal points.** -/
theorem SecSp.ext_tot {ξ ξ' : (SecSp 𝒜 h) 0} (h1 : SecSp.par ξ = SecSp.par ξ') (h2 : ∀ y ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts, SecSp.tot D ξ y = SecSp.tot D ξ' y) : ξ = ξ' := by
  have h3 : ∀ y ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts, SecSp.val ξ y = SecSp.val ξ' y := fun y hy => by
    have h4 := h2 y hy
    rw [SecSp.tot, SecSp.tot, h1] at h4
    exact add_left_cancel h4
  have hc : ∀ ξ : (SecSp 𝒜 h) 0, Continuous (SecSp.val ξ) := fun ξ => (EndSystem.mem_maps.1 (sev_mem (isMatched_mapBundle 𝒜 h) (SecSp.sect ξ)).1).1
  have hS : (B.punct ∪ (NodedSurface.sigma Y).nodalPts).Finite := by
    have := (endSystem δ hB).finite_pts
    refine this.subset fun x hx => (mem_pts_iff hB).2 hx
  refine SecSp.ext h1 fun y => ?_
  by_cases hy : y ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts
  · have h4 : ∀ᶠ z in 𝓝[≠] y, SecSp.val ξ z = SecSp.val ξ' z := by
      have h5 : ∀ᶠ z in 𝓝[≠] y, z ∉ (B.punct ∪ (NodedSurface.sigma Y).nodalPts) := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [(hS.sdiff (t := {y})).isClosed.isOpen_compl.mem_nhds (fun h => h.2 rfl)] with z hz hzy hz'
        exact hz ⟨hz', hzy⟩
      exact h5.mono fun z hz => h3 z hz
    obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) y).exists_polar_mem h4
    have hpol : Tendsto (fun s : ℝ => (NodedSurface.sigma Y).polar (𝔅.chart y) (s, 0)) atTop (𝓝 y) := fun U hU => by
      obtain ⟨s, hs⟩ := (chart_hol (𝔅 := 𝔅) y).exists_polar_nhds hU
      exact mem_map.2 (mem_atTop_sets.2 ⟨s, fun s' hs' => (hs (s', 0) hs').2⟩)
    refine tendsto_nhds_unique (((hc ξ).tendsto y).comp hpol) ((((hc ξ').tendsto y).comp hpol).congr' ?_)
    filter_upwards [eventually_ge_atTop s] with s' hs'
    exact (hs (s', 0) hs').2.symm
  · exact h3 y hy

/-- A point of a disc is the center or has polar coordinates. -/
lemma disc_cases (𝔅 : BuildingDisks B) {q : Pr B × Bool} {y : (NodedSurface.sigma Y).S} (hy : y ∈ 𝔅.disc (pairPt q)) : y = pairPt q ∨ ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ y = (NodedSurface.sigma Y).polar (𝔅.chart (pairPt q)) p := by
  obtain ⟨w, hw, rfl⟩ := hy
  by_cases h0 : w = 0
  · left
    have h1 := chart_hol (𝔅 := 𝔅) (pairPt q)
    rw [h0, ← h1.2.1, (𝔅.chart (pairPt q)).left_inv h1.1]
  · right
    obtain ⟨p, rfl, -⟩ := exists_expPolar_eq h0
    refine ⟨p, ?_, rfl⟩
    rw [mem_closedBall_zero_iff, GWMemoir.norm_expPolar, Real.exp_le_one_iff] at hw
    nlinarith [Real.pi_pos]

/-- The section does not change if all readings are the given maps. -/
theorem SecSplice.md_self (T : SecSplice Λ c 𝒜 h) (ξ : (SecSp 𝒜 h) 0) : T.md (fun j => T.rd j ξ) ξ = ξ := by
  refine SecSp.ext_tot (D := D) ?_ fun y hy => ?_
  · rw [T.par_md]
    exact Prod.ext (funext fun z => T.rd_par z ξ) rfl
  · have hy' : y ∉ B.punct := fun h => hy (Or.inl h)
    by_cases h1 : ∃ q, y ∈ 𝔅.disc (pairPt (B := B) q)
    · obtain ⟨⟨j, b⟩, h1⟩ := h1
      rcases disc_cases 𝔅 h1 with rfl | ⟨p, hp, rfl⟩
      · exact absurd (pairPt_mem (j, b)) hy
      · exact T.tot_md_eq _ ξ j b hp hy' rfl
    · exact T.tot_md_off _ _ y hy' fun q hq => h1 ⟨q, hq⟩

end SFT.Filler

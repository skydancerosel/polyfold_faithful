import GWMemoir.Torus4GlobR4c

/-!
# Theorem 2.55 for a smooth family of diffeomorphisms on the section space

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66), for the relabelling `14 | 23` of `GWMemoir.Torus4GlobS2`.

On a surface without nodes whose charts are onto `ℝ²`, at a constant map, let `N_κ` be
diffeomorphisms with `N_κ y = Nf (κ, y)` for `κ ∈ Λ`, `Nf` smooth at the points of `Λ × S`.

* **`t4r4_exists_blockFam`**: near every `κ₀ ∈ Λ` there is a family of sc-operators of the
  blocks in the class `IsScFam n` for every `n`, which maps the representatives of `η` to those
  of `η ∘ N_κ` (uniform compact sets `t4r4_K`, cut-off `χ(κ)` of `ContDiffBump`, the family
  `t4r4_fam`).
* `t4r4_exists_proj`: an sc-operator of the blocks with values in the section space which is the
  identity there (the operator `secOp` of `GWMemoir.ChartChangeDensity`); `t4r4_codRestrict`.
* **`t4r4_exists_secFam`**: the family on `H^{3,δ₀}_c(S, u*TQ)`: `P ∘ F(κ) ∘ ι`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Reparam255
open GWMemoir.Neck (IsScFam isScFam_const)

noncomputable section

namespace GWMemoir

/-! ## 1. The family on the blocks near `κ₀` -/

section Blocks

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q)
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
  {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

variable (Nf) in
/-- The coefficients `χ(κ) · aComp_κ` jointly in `(κ, p)`. -/
def t4r4_b (A : SectionAtlas (E := E) X u) (χ : ℂ → ℝ) (ρ : Fin A.nd → X.S → ℝ) (o t : SIx A)
    (q : ℂ × (ℝ × ℝ)) : ℝ :=
  if o.2 = t.2 then χ q.1 * t4r4_a Nf (ρ t.1) (A.center o.1) (A.ε o.1) (A.center t.1) (A.ε t.1) q
  else 0

include hX hT hu hΛ hNf hN in
/-- **The family form of Theorem 2.55 on the blocks**: near every `κ₀ ∈ Λ`, a family of
sc-operators of the blocks in the class `IsScFam n` for every `n`, mapping the representatives
of `η` to those of `η ∘ N_κ`. -/
theorem t4r4_exists_blockFam (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ F : ℂ → ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono),
        (∀ n, IsScFam n ℂ (blocks A δ h0 hmono) (blocks A δ h0 hmono) B F) ∧
        ∀ κ ∈ B, ∀ (η : Section E X) (v : (blocks A δ h0 hmono) 0), IsRep η v →
          IsRep (A := A) (η ∘ N κ) (F κ 0 v) := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  obtain ⟨r, hr, hrΛ, htube⟩ := t4r4_tube hT hΛ hNf A.center A.ε
    (fun j => tsupport (ρ j : X.S → ℝ)) (fun j => discSet (A.center j) (A.ε j))
    (fun _ => isClosed_tsupport _) (fun _ => isOpen_discSet _ _) hρ' hκ₀
  set K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ) := fun i j =>
    t4r4_K Nf κ₀ r (A.center i) (A.ε i) (tsupport (ρ j : X.S → ℝ)) with hKdef
  have hK : ∀ i j, IsCompact (K i j) := fun i j =>
    t4r4_isCompact_K hT hNf hrΛ _ _ (isClosed_tsupport _)
  have hKs : ∀ i j, K i j ⊆ openStrip := fun i j => t4r4_K_sub.trans closedDisc_sub
  have hC : ∀ i j, IsCompact (Metric.closedBall κ₀ r ×ˢ K i j) := fun i j =>
    (isCompact_closedBall κ₀ r).prod (hK i j)
  have hCU : ∀ i j, Metric.closedBall κ₀ r ×ˢ K i j ⊆
      t4r4_U' Λ Nf (A.center i) (A.ε i) (A.center j) (A.ε j) := fun i j q hq =>
    ⟨⟨hrΛ hq.1, mem_univ _⟩, t4r4_K_tube (htube i j) hq.1 hq.2⟩
  choose Ψ hΨ O hO hCO hOU hΨO using fun i j =>
    t4r4_exists_Ψ hT hΛ hNf (A.center i) (A.ε i) (A.center j) (A.ε j) (hC i j) (hCU i j)
  -- the cut-off in `κ`
  let χ : ContDiffBump κ₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχ : ContDiff ℝ ∞ (χ : ℂ → ℝ) := χ.contDiff
  have hχs : tsupport (χ : ℂ → ℝ) ⊆ Metric.closedBall κ₀ r := by
    rw [χ.tsupport_eq]
    exact Metric.closedBall_subset_closedBall (by change r / 2 ≤ r; linarith)
  have hχ1 : ∀ κ ∈ Metric.ball κ₀ (r / 4), χ κ = 1 := fun κ hκ =>
    χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hκ)
  set B := Metric.ball κ₀ (r / 4) with hBdef
  have hBr : B ⊆ Metric.closedBall κ₀ r :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))
  set b := t4r4_b Nf A χ (fun j => ρ j) with hbdef
  have hyp : ∀ o t, rp255_Hyp (K o.1 t.1) B (b o t) (Ψ o.1 t.1) := fun o t =>
    { isOpen := Metric.isOpen_ball
      smooth_b := by
        by_cases h : o.2 = t.2
        · have e : b o t = fun q => χ q.1 * t4r4_a Nf (ρ t.1) (A.center o.1) (A.ε o.1)
              (A.center t.1) (A.ε t.1) q := funext fun q => by simp only [hbdef, t4r4_b, if_pos h]
          rw [e]
          exact t4r4_contDiff_χa hT hΛ hNf hχ hχs hrΛ (htube o.1 t.1)
        · have e : b o t = fun _ => 0 := funext fun q => by simp only [hbdef, t4r4_b, if_neg h]
          rw [e]
          exact contDiff_const
      supp_b := fun q hq => by
        simp only [hbdef, t4r4_b]
        split_ifs
        · exact t4r4_χa_supp hχs q hq
        · rfl
      smooth_Ψ := hΨ o.1 t.1
      cond := fun κ hκ => t4r4_cond hT hN (A.ε_pos _).ne' (A.ε_pos _).ne' (hΨ _ _) (hO _ _)
        (hOU _ _) (hΨO _ _) fun p hp => hCO _ _ ⟨hBr hκ, hp⟩ }
  refine ⟨B, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hBr.trans hrΛ,
    t4r4_fam A δ h0 hmono hK hKs b Ψ, fun n => t4r4_fam_isScFam A δ h0 hmono hK hKs b Ψ hyp n,
    fun κ hκ η v hv => ?_⟩
  have hκΛ : κ ∈ Λ := hrΛ (hBr hκ)
  have hsub : ∀ i j, pieceK ((ρ j : X.S → ℝ) ∘ N κ) (A.center i) (A.ε i) ⊆ K i j :=
    fun i j p hp => by
      have h2 := hp.2
      rw [mem_preimage, tsupport_comp_N] at h2
      refine t4r4_mem_K (hBr hκ) hp.1 ?_
      change Nf (κ, X.discPt (A.center i) (A.ε i) p) ∈ _
      rw [← hN κ hκΛ]
      exact h2
  refine t4r4_fam_isRep hT hu hρ' (isEmpty_neck_of_nodes_empty hX A) (Nκ := N κ)
    (fun o t => ⟨rp255_contDiff_slice (hyp o t).smooth_b κ,
      rp255_tsupport_slice (hK _ _).isClosed (hyp o t).supp_b κ⟩)
    (fun i j => t4r4_cond hT hN (A.ε_pos _).ne' (A.ε_pos _).ne' (hΨ _ _) (hO _ _) (hOU _ _)
      (hΨO _ _) fun p hp => hCO _ _ ⟨hBr hκ, hp⟩)
    (fun o t => ?_) hsub (fun i j p hp => ?_) hv
  · funext x
    simp only [hbdef, t4r4_b, aComp]
    split_ifs
    · exact congrFun (t4r4_χa_eq hN hκΛ (hχ1 κ hκ)) x
    · rfl
  · rw [hΨO i j _ (hCO i j ⟨hBr hκ, hsub i j hp⟩), t4r4_mt_eq hN hκΛ]

end Blocks

/-! ## 2. The projection onto the section space -/

section Proj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m}

/-- **An sc-operator of the blocks with values in the section space, the identity there**
(constant map, no nodes, charts onto `ℝ²`). -/
theorem t4r4_exists_proj (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q} {u : X.S → Q}
    (hu : ∀ x, u x = q) (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) :
    ∃ P : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono),
      (∀ w, P 0 w ∈ sectionSpace A δ h0 hmono) ∧ ∀ v ∈ sectionSpace A δ h0 hmono, P 0 v = v := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ' : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  choose D hDK hDψ using fun i j : Fin A.nd =>
    exists_chartChange hT (ρ := ρ j) (A.ε_pos i).ne' (A.ε_pos j).ne' (hρ' j)
  have hc : ∀ i j, ContDiff ℝ ∞ (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) :=
    fun i j => contDiff_coefS hT (ρ j) _ _ _ _ (hρ' j)
  have hs : ∀ i j, tsupport (coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j)) ⊆
      (D i j).K := fun i j => (hDK i j).symm ▸ tsupport_coefS_sub hT _ _ _ _ _
  have hnn := isEmpty_neck_of_nodes_empty hX A
  have huc : Continuous u := continuous_const.congr fun x => (hu x).symm
  have hS := sectionSpace_eq_of_nodes_empty huc hX A δ h0 hmono
  set Φ := secOp δ h0 hmono D (fun i j => coefS (ρ j) (A.center i) (A.ε i) (A.center j) (A.ε j))
    hc hs with hΦ
  let T : Set ((blocks A δ h0 hmono) 0) :=
    (univ.pi fun _ => {g : (Neck.scCyl δ h0 hmono) 0 |
      ∃ φ, ∃ hφ : IsTest φ, g = toH (3 + 0) (Neck.δ_nonneg δ h0 hmono 0) hφ}) ×ˢ univ
  have hd : Dense T :=
    (dense_pi univ fun _ _ => dense_test (3 + 0) (Neck.δ_nonneg δ h0 hmono 0)).prod dense_univ
  have hmem : ∀ w, Φ 0 w ∈ sectionSpace A δ h0 hmono := by
    intro w
    have h1 : Φ 0 w ∈ closure (Φ 0 '' T) :=
      image_closure_subset_closure_image (Φ 0).continuous ⟨w, hd w, rfl⟩
    rw [hS]
    refine closure_minimal (image_subset_iff.2 fun w hw => ?_)
      (sectionsClosed_of_nodes_empty huc hX A δ h0 hmono) h1
    exact secOp_mem hX hT hu hρ' hDK hDψ hc hs hnn fun ik => hw.1 ik (mem_univ _)
  have hop : IsScOperator (Φ 0) := fun n => ⟨Φ n, toBase_secOp _ _ _ _ hnn n⟩
  refine ⟨hop.toScOperator, fun w => ?_, fun v hv => ?_⟩
  · rw [IsScOperator.toScOperator_zero]; exact hmem w
  · rw [IsScOperator.toScOperator_zero]
    exact secOp_fix hT hu hρ' hDK hDψ hc hs hnn (hS ▸ hv)

/-- An sc-operator with values in an sc-subspace, as an sc-operator into it. -/
def t4r4_codRestrict {F : ScBanach} {S : Submodule ℝ (F 0)} (h : F.IsScSubspace S)
    (P : ScOperator F F) (hP : ∀ w, P 0 w ∈ S) : ScOperator F (F.ofSubspace h) where
  lvl n := (P n).codRestrict (F.levelSub S n) fun x => by
    rw [ScBanach.mem_levelSub, P.toBase_comm]
    exact hP _
  incl_comm n x := Subtype.ext (P.incl_comm n x)

lemma t4r4_codRestrict_apply {F : ScBanach} {S : Submodule ℝ (F 0)} (h : F.IsScSubspace S)
    (P : ScOperator F F) (hP : ∀ w, P 0 w ∈ S) (w : F 0) :
    ((t4r4_codRestrict h P hP 0 w).1 : F 0) = P 0 w := rfl

end Proj

/-! ## 3. The family on the section space -/

section Sec

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q)
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
  {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hX hT hu hΛ hNf hN in
/-- **The family form of Theorem 2.55 on `H^{3,δ₀}_c(S, u*TQ)`**: near every `κ₀ ∈ Λ`, a family
of sc-operators of the section space in the class `IsScFam n` for every `n`, which maps the
representatives of `η` to those of `η ∘ N_κ`. -/
theorem t4r4_exists_secFam (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (hd : SectionsDense A δ h0 hmono) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ F : ℂ → ScOperator (sectionSc A δ h0 hmono hd) (sectionSc A δ h0 hmono hd),
        (∀ n, IsScFam n ℂ (sectionSc A δ h0 hmono hd) (sectionSc A δ h0 hmono hd) B F) ∧
        ∀ κ ∈ B, ∀ (η : Section E X) (x : (sectionSc A δ h0 hmono hd) 0), IsRep η x.1 →
          IsRep (A := A) (η ∘ N κ) (F κ 0 x).1 := by
  obtain ⟨B, hBo, hκB, hBΛ, F, hF, hrep⟩ :=
    t4r4_exists_blockFam hX hT hu hΛ hNf hN A δ h0 hmono hκ₀
  obtain ⟨P, hPm, hPf⟩ := t4r4_exists_proj hX hT hu A δ h0 hmono
  set P' := t4r4_codRestrict hd P hPm
  refine ⟨B, hBo, hκB, hBΛ, fun κ => P'.comp ((F κ).comp hd.inclOp),
    fun n => (hF n).sandwich _ _, fun κ hκ η x hx => ?_⟩
  have hm : F κ 0 x.1 ∈ sectionSpace A δ h0 hmono :=
    transferComp_mem (hX := hX) (hu := hu) (N := N κ) (fun η' v hv => hrep κ hκ η' v hv) x.1 x.2
  change IsRep (A := A) (η ∘ N κ) (P 0 (F κ 0 x.1))
  rw [hPf _ hm]
  exact hrep κ hκ η x.1 hx

end Sec

end GWMemoir

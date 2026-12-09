import GWMemoir.Torus4ZG3

/-!
# The hat gluing of forms on `12 | 34` read on `S²`, I: pull-backs of `g ξ` in families

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.3 (Lemma 3.17, pp. 72–74), for the fibre `H^{2,δ₀}` of `W` over a constant map.

The hat gluing `⊕̂_a` of forms, read on `S²`, multiplies the forms of the two spheres by the
cut-offs of the gluing before pulling them back by Möbius maps.  The multiplier is put inside the
pull-back: `ξ ↦ N_κ^*(g ξ) = (g ∘ N_κ) · N_κ^* ξ`.  Its coefficients are those of
`GWMemoir.Torus4ZQ2` with the partition of unity `ρ_j` replaced by `g ρ_j`
(`zqA_mul`), so the proofs of `GWMemoir.Torus4ZQ2`, `GWMemoir.Torus4ZQ3` carry over.

* `zwMul g ξ = g ξ`; `zqPull_zwMul`: `N^*(g ξ) = (g ∘ N) N^* ξ`; `formDiscRep_zwMul`.
* `zqA_mul`, `zw_piece_sum`: the pieces with `g ρ_j` sum to the representative of `N^*(g ξ)`.
* `zw_fam_isRep`: the family `zq_fam` with these coefficients maps the representatives of `ξ`
  to those of `N_κ^*(g ξ)`.
* **`zw_exists_formFam`**, **`zw_exists_fibreFam`**: near every `κ₀ ∈ Λ`, a family in the class
  `IsScFam n` for every `n` (on the fibre blocks, resp. on the fibre for holomorphic `N_κ`),
  mapping the representatives of `ξ` to those of `N_κ^*(g ξ)`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Polyfold Polyfold.CylinderSobolev
open GWMemoir.Reparam255
open GWMemoir.Neck (IsScFam isScFam_const famCodRestrict famCodRestrict_apply)

noncomputable section

namespace GWMemoir

/-! ## 1. The form `g ξ` -/

section Mul

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m}

/-- The form `g ξ`, `g` a function on `S`. -/
def zwMul (g : X.S → ℝ) (ξ : Form E X) : Form E X := fun y => g y • ξ y

lemma zwMul_apply (g : X.S → ℝ) (ξ : Form E X) (y : X.S) : zwMul g ξ y = g y • ξ y := rfl

lemma zwMul_add (g : X.S → ℝ) (ξ η : Form E X) : zwMul g (ξ + η) = zwMul g ξ + zwMul g η := by
  funext y; simp [zwMul]

/-- **`N^*(g ξ) = (g ∘ N) N^* ξ`.** -/
lemma zqPull_zwMul (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (g : X.S → ℝ) (ξ : Form E X) :
    zqPull N (zwMul g ξ) = zwMul (g ∘ N) (zqPull N ξ) := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  rfl

lemma zqPull_add (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) (ξ η : Form E X) :
    zqPull N (ξ + η) = zqPull N ξ + zqPull N η := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  rfl

/-- The disc representative of `g ξ` is `g` times that of `ξ`. -/
lemma formDiscRep_zwMul {u : X.S → Q} (A : SectionAtlas (E := E) X u) (i : Fin A.nd) (d : Fin 2)
    (k : Fin (Module.finrank ℝ E)) (g : X.S → ℝ) (ξ : Form E X) (p : ℝ × ℝ) :
    formDiscRep A i d k (zwMul g ξ) p =
      g (X.discPt (A.center i) (A.ε i) p) * formDiscRep A i d k ξ p := by
  simp only [formDiscRep, formAt, zwMul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, smul_apply, map_smul, smul_eq_mul]
  ring

/-- `g ξ` is anti-linear off the nodes when `ξ` is. -/
lemma IsAntiOff.zwMul {J : AlmostComplexStructure E Q} {u : X.S → Q} {ξ : Form E X}
    (h : IsAntiOff J X u ξ) (g : X.S → ℝ) : IsAntiOff J X u (zwMul g ξ) :=
  fun x hx => Submodule.smul_mem _ (g x) (h x hx)

end Mul

/-! ## 2. The coefficients with `g ρ_j` -/

section Coef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m}

/-- **The coefficients of `g ρ_j` are those of `ρ_j` times `g ∘ N`.** -/
lemma zqA_mul (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞) {u : X.S → Q}
    (A : SectionAtlas (E := E) X u) (ρ : Fin A.nd → X.S → ℝ) (g : X.S → ℝ) (o t : Ix A)
    (p : ℝ × ℝ) :
    zqA N A (fun j y => g y * ρ j y) o t p =
      g (N (X.discPt (A.center o.1) (A.ε o.1) p)) * zqA N A ρ o t p := by
  unfold zqA
  split_ifs
  · simp only [zqCoef, mCoef]
    ring
  · simp

variable (hT : ChartsOnto X) {q : Q} {u : X.S → Q} (hu : ∀ x, u x = q)
  {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} {A : SectionAtlas (E := E) X u}
  {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))

include hT hu hρ in
/-- **The pieces with `g ρ_j` sum to the representative of `N^*(g ξ)`.** -/
lemma zw_piece_sum (g : X.S → ℝ) (i : Fin A.nd) (d : Fin 2) (k : Fin (Module.finrank ℝ E))
    (ξ : Form E X) (p : ℝ × ℝ) :
    ∑ t : Ix A, zqA N A (fun j y => g y * ρ j y) (i, d, k) t p *
        formDiscRep A t.1 t.2.1 t.2.2 ξ (mtrans N (A.center i) (A.ε i) (A.center t.1) (A.ε t.1) p) =
      formDiscRep A i d k (zqPull N (zwMul g ξ)) p := by
  simp only [zqA_mul, mul_assoc]
  rw [← Finset.mul_sum, zq_piece_sum hT hu hρ i d k ξ p, zqPull_zwMul, formDiscRep_zwMul]
  rfl

end Coef

/-! ## 3. The family on representatives -/

section Rep

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {q : Q} {u : X.S → Q}
  (hu : ∀ x, u x = q) {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  {K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ)} {hK : ∀ i j, IsCompact (K i j)}
  {hKs : ∀ i j, K i j ⊆ openStrip} {b : Ix A → Ix A → ℂ × (ℝ × ℝ) → ℝ}
  {Ψ : Fin A.nd → Fin A.nd → ℂ × (ℝ × ℝ) → ℝ × ℝ}
  {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))

include hT hu hρ in
/-- **At a parameter where `b(κ, ·)` is the coefficient of `g ρ_j` and `Ψ(κ, ·)` the
transition on the pieces, the family maps the representatives of `ξ` to those of
`N^*(g ξ)`.** -/
theorem zw_fam_isRep (g : X.S → ℝ) (hnn : IsEmpty (Fin A.nn))
    {Nκ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    {κ : ℂ} (hb : ∀ o t, ContDiff ℝ ∞ (fun x => b o t (κ, x)) ∧
      tsupport (fun x => b o t (κ, x)) ⊆ K o.1 t.1)
    (hcond : ∀ i j, rp255_Cond (K i j) fun x => Ψ i j (κ, x))
    (hbeq : ∀ o t, (fun x => b o t (κ, x)) = zqA Nκ A (fun j y => g y * ρ j y) o t)
    (hψ : ∀ i j, ∀ p ∈ pieceK ((fun y => g y * ρ j y) ∘ Nκ) (A.center i) (A.ε i),
      Ψ i j (κ, p) = mtrans Nκ (A.center i) (A.ε i) (A.center j) (A.ε j) p)
    {ξ : Form E X} {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A) (zqPull Nκ (zwMul g ξ)) (zq_fam A δ h0 hmono hK hKs b Ψ κ 0 v) := by
  refine ⟨fun i d k => ?_, fun j => isEmptyElim j⟩
  have hd := Neck.δ_nonneg δ h0 hmono 0
  have hval : (H.val (fDiscBlock (zq_fam A δ h0 hmono hK hKs b Ψ κ 0 v) i d k) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ t, (valCLM (2 + 0) hd
        (rp255_core (hK i t.1) (hKs i t.1) 2 δ h0 hmono (b (i, d, k) t) (Ψ i t.1) κ 0 (v.1 t)) :
          ℝ × ℝ → ℝ) x := by
    have e : valCLM (2 + 0) hd ((zq_fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 (i, d, k)) =
        ∑ t, valCLM (2 + 0) hd (rp255_core (hK i t.1) (hKs i t.1) 2 δ h0 hmono (b (i, d, k) t)
          (Ψ i t.1) κ 0 (v.1 t)) := by
      rw [zq_fam_apply]
      exact map_sum (valCLM (2 + 0) hd) _ _
    change (valCLM (2 + 0) hd ((zq_fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 (i, d, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e]
    exact Lp.coeFn_fun_finsetSum _ _
  have h2 : ∀ t : Ix A, (valCLM (2 + 0) hd
      (rp255_core (hK i t.1) (hKs i t.1) 2 δ h0 hmono (b (i, d, k) t) (Ψ i t.1) κ 0 (v.1 t)) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => b (i, d, k) t (κ, x) *
          valCLM (2 + 0) hd (v.1 t) (Ψ i t.1 (κ, x)) :=
    fun t => rp255_coeFn_opH (hK i t.1) (hKs i t.1) (K := K i t.1) ⟨hb (i, d, k) t, hcond i t.1⟩
      hd hd (v.1 t)
  have h3 : ∀ t : Ix A, (fun x => b (i, d, k) t (κ, x) *
      valCLM (2 + 0) hd (v.1 t) (Ψ i t.1 (κ, x))) =ᵐ[cyl]
        fun x => b (i, d, k) t (κ, x) * formDiscRep A t.1 t.2.1 t.2.2 ξ (Ψ i t.1 (κ, x)) :=
    fun t => ChartChange.comp_congr (D := rp255_cc (hK i t.1) (hKs i t.1) (hcond i t.1))
      (hb (i, d, k) t).2 (hv.1 t.1 t.2.1 t.2.2)
  filter_upwards [hval, ae_all_iff.2 h2, ae_all_iff.2 h3] with x hx1 hx2 hx3
  rw [hx1, ← zw_piece_sum hT hu hρ (N := Nκ) g i d k ξ x]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hx2 t, hx3 t]
  have hb' : b (i, d, k) t (κ, x) = zqA Nκ A (fun j y => g y * ρ j y) (i, d, k) t x :=
    congrFun (hbeq (i, d, k) t) x
  by_cases hp : x ∈ pieceK ((fun y => g y * ρ t.1 y) ∘ Nκ) (A.center i) (A.ε i)
  · rw [hb', hψ i t.1 x hp]
  · have h0 : zqA Nκ A (fun j y => g y * ρ j y) (i, d, k) t x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        hp (tsupport_zqA hT Nκ A (fun j y => g y * ρ j y) (i, d, k) t h)
    rw [hb', h0, zero_mul, zero_mul]

end Rep

/-! ## 4. The family near `κ₀` -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q)
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
  {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hX hT hu hΛ hNf hN in
/-- **The family form of Theorem 2.55 for `ξ ↦ N_κ^*(g ξ)`**: near every `κ₀ ∈ Λ`, a family of
sc-operators of the fibre blocks in the class `IsScFam n` for every `n`, mapping the
representatives of `ξ` to those of `N_κ^*(g ξ)`. -/
theorem zw_exists_formFam (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (g : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ F : ℂ → ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono),
        (∀ n, IsScFam n ℂ (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) B F) ∧
        ∀ κ ∈ B, ∀ (ξ : Form E X) (v : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ v →
          IsFormRep (A := A) (zqPull (N κ) (zwMul g ξ)) (F κ 0 v) := by
  obtain ⟨ρ, hρ⟩ := exists_partition hX hT A
  have hρ0 : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j) := hρ
  set ρ' : Fin A.nd → C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯ := fun j => g * ρ j with hρ'def
  have hρ' : ∀ j, tsupport (ρ' j) ⊆ discSet (A.center j) (A.ε j) := fun j =>
    (tsupport_mul_subset_right (f := (g : X.S → ℝ)) (g := (ρ j : X.S → ℝ))).trans (hρ0 j)
  obtain ⟨r, hr, hrΛ, htube⟩ := t4r4_tube hT hΛ hNf A.center A.ε
    (fun j => tsupport (ρ' j : X.S → ℝ)) (fun j => discSet (A.center j) (A.ε j))
    (fun _ => isClosed_tsupport _) (fun _ => isOpen_discSet _ _) hρ' hκ₀
  set K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ) := fun i j =>
    t4r4_K Nf κ₀ r (A.center i) (A.ε i) (tsupport (ρ' j : X.S → ℝ)) with hKdef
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
  set b := zqB Nf A χ (fun j => ρ' j) with hbdef
  have hyp : ∀ o t, rp255_Hyp (K o.1 t.1) B (b o t) (Ψ o.1 t.1) := fun o t =>
    { isOpen := Metric.isOpen_ball
      smooth_b := by
        by_cases h : o.2.2 = t.2.2
        · have e : b o t = fun q => χ q.1 * t4r4_a Nf (ρ' t.1) (A.center o.1) (A.ε o.1)
              (A.center t.1) (A.ε t.1) q *
                zqJf Nf (A.center o.1) (A.ε o.1) (A.center t.1) o.2.1 t.2.1 q :=
            funext fun q => by simp only [hbdef, zqB, if_pos h]
          rw [e]
          exact zq_contDiff_χaJ hT hΛ hNf hχ hχs hrΛ (htube o.1 t.1)
        · have e : b o t = fun _ => 0 := funext fun q => by simp only [hbdef, zqB, if_neg h]
          rw [e]
          exact contDiff_const
      supp_b := fun q hq => by
        simp only [hbdef, zqB]
        split_ifs
        · rw [t4r4_χa_supp hχs q hq, zero_mul]
        · rfl
      smooth_Ψ := hΨ o.1 t.1
      cond := fun κ hκ => t4r4_cond hT hN (A.ε_pos _).ne' (A.ε_pos _).ne' (hΨ _ _) (hO _ _)
        (hOU _ _) (hΨO _ _) fun p hp => hCO _ _ ⟨hBr hκ, hp⟩ }
  refine ⟨B, Metric.isOpen_ball, Metric.mem_ball_self (by positivity), hBr.trans hrΛ,
    zq_fam A δ h0 hmono hK hKs b Ψ, fun n => zq_fam_isScFam A δ h0 hmono hK hKs b Ψ hyp n,
    fun κ hκ ξ v hv => ?_⟩
  have hκΛ : κ ∈ Λ := hrΛ (hBr hκ)
  have hsub : ∀ i j, pieceK ((fun y => g y * ρ j y) ∘ N κ) (A.center i) (A.ε i) ⊆ K i j :=
    fun i j p hp => by
      have h2 := hp.2
      rw [mem_preimage, tsupport_comp_N] at h2
      refine t4r4_mem_K (hBr hκ) hp.1 ?_
      change Nf (κ, X.discPt (A.center i) (A.ε i) p) ∈ _
      rw [← hN κ hκΛ]
      exact h2
  refine zw_fam_isRep hT hu hρ0 g (isEmpty_neck_of_nodes_empty hX A) (Nκ := N κ)
    (fun o t => ⟨rp255_contDiff_slice (hyp o t).smooth_b κ,
      rp255_tsupport_slice (hK _ _).isClosed (hyp o t).supp_b κ⟩)
    (fun i j => t4r4_cond hT hN (A.ε_pos _).ne' (A.ε_pos _).ne' (hΨ _ _) (hO _ _) (hOU _ _)
      (hΨO _ _) fun p hp => hCO _ _ ⟨hBr hκ, hp⟩)
    (fun o t => zqB_eq hN A (fun j => ρ' j) o t hκΛ (hχ1 κ hκ)) (fun i j p hp => ?_) hv
  rw [hΨO i j _ (hCO i j ⟨hBr hκ, hsub i j hp⟩), t4r4_mt_eq hN hκΛ]

end Main

/-! ## 5. The family on the fibre -/

section Fibre

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q)
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q)
variable {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

include hX hu in
/-- An sc-operator of the fibre blocks mapping the representatives of `ξ` to those of
`N^*(g ξ)`, for a holomorphic `N`, maps `fibreSpace` into itself. -/
lemma zw_formFam_mem {N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (g : X.S → ℝ)
    (hhol : ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x).comp (X.j.J x) =
      (X.j.J (N x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) N x))
    {T : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono)}
    (hT' : ∀ (ξ : Form E X) (v : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ v →
      IsFormRep (A := A) (zqPull N (zwMul g ξ)) (T 0 v)) :
    ∀ v ∈ fibreSpace J A δ h0 hmono, T 0 v ∈ fibreSpace J A δ h0 hmono := by
  have h0' : ∀ v ∈ formsSub J A δ h0 hmono, T 0 v ∈ formsSub J A δ h0 hmono := by
    rintro v ⟨ξ, ha, hr⟩
    exact ⟨zqPull N (zwMul g ξ), zqPull_isAntiOff J hX hu hhol (ha.zwMul g), hT' ξ v hr⟩
  intro v hv
  have hv' : v ∈ closure (formsSub J A δ h0 hmono : Set ((fibreBlocks A δ h0 hmono) 0)) := by
    rw [← Submodule.topologicalClosure_coe]; exact hv
  exact closure_minimal (s := T 0 '' (formsSub J A δ h0 hmono : Set _))
    (t := (fibreSpace J A δ h0 hmono : Set _))
    (by rintro _ ⟨w, hw, rfl⟩; exact formsSub_le J A δ h0 hmono (h0' w hw))
    (isClosed_fibreSpace J A δ h0 hmono)
    (image_closure_subset_closure_image (T 0).continuous ⟨v, hv', rfl⟩)

variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
  {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hX hT hu hΛ hNf hN in
/-- **The family form of Theorem 2.55 for `ξ ↦ N_κ^*(g ξ)` on the fibre `H^{2,δ₀}`**, for a
smooth family of holomorphic diffeomorphisms: near every `κ₀ ∈ Λ`, a family of sc-operators of
the fibre in the class `IsScFam n` for every `n`, mapping the representatives of `ξ` to those of
`N_κ^*(g ξ)`. -/
theorem zw_exists_fibreFam (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) (hd : FormsDense J A δ h0 hmono) (g : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯)
    (hhol : ∀ κ ∈ Λ, ∀ x, (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N κ) x).comp (X.j.J x) =
      (X.j.J (N κ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (N κ) x))
    {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ F : ℂ → ScOperator (fibreSc J A δ h0 hmono hd) (fibreSc J A δ h0 hmono hd),
        (∀ n, IsScFam n ℂ (fibreSc J A δ h0 hmono hd) (fibreSc J A δ h0 hmono hd) B F) ∧
        ∀ κ ∈ B, ∀ (ξ : Form E X) (x : (fibreSc J A δ h0 hmono hd) 0), IsFormRep ξ x.1 →
          IsFormRep (A := A) (zqPull (N κ) (zwMul g ξ)) (F κ 0 x).1 := by
  obtain ⟨B, hBo, hκB, hBΛ, F, hF, hrep⟩ :=
    zw_exists_formFam hX hT hu hΛ hNf hN A δ h0 hmono g hκ₀
  set T : ℂ → ScOperator (fibreSc J A δ h0 hmono hd) (fibreBlocks A δ h0 hmono) :=
    fun κ => (F κ).comp hd.inclOp with hTdef
  have hmem : ∀ κ ∈ B, ∀ x, T κ 0 x ∈ fibreSpace J A δ h0 hmono := fun κ hκ x =>
    zw_formFam_mem J hX hu g (hhol κ (hBΛ hκ)) (hrep κ hκ) x.1 x.2
  have hTf : ∀ n, IsScFam n ℂ (fibreSc J A δ h0 hmono hd) (fibreBlocks A δ h0 hmono) B T :=
    fun n => (hF n).sandwich (ScOperator.id _) hd.inclOp
  refine ⟨B, hBo, hκB, hBΛ, famCodRestrict hd T,
    fun n => Neck.IsScFam.codRestrict hd hBo hmem (hTf n), fun κ hκ ξ x hx => ?_⟩
  have e : ((famCodRestrict hd T κ 0 x).1 : (fibreBlocks A δ h0 hmono) 0) = F κ 0 x.1 :=
    famCodRestrict_apply hd (hmem κ hκ) 0 x
  change IsFormRep (A := A) (zqPull (N κ) (zwMul g ξ))
    ((famCodRestrict hd T κ 0 x).1 : (fibreBlocks A δ h0 hmono) 0)
  rw [e]
  exact hrep κ hκ ξ x.1 hx

end Fibre

end GWMemoir

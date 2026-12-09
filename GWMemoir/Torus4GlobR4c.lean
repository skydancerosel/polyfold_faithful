import GWMemoir.Torus4GlobR4b

/-!
# The block operators of a smooth family of diffeomorphisms

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.1 (p. 66), for the relabelling `14 | 23` of `GWMemoir.Torus4GlobS2`.

The operator `η ↦ η ∘ N` of `GWMemoir.Torus4GlobR1` acts on the blocks as
`(Tv)_o = ∑_t a_{o,t} · (v_t ∘ mtrans_{o,t})` (`aComp`, `mtrans`).  For a family `N_κ`:

* `t4r4_a`: the coefficient `discCut · (ρ_j ∘ N_κ ∘ discPt_i) / (discCut ∘ mtrans)` jointly in
  `(κ, p)`; times a cut-off `χ(κ)` it is smooth on `ℂ × ℝ²` (`t4r4_contDiff_χa`), it vanishes
  off the uniform compact set (`t4r4_χa_supp`), and it is `mCoef` where `χ = 1`
  (`t4r4_χa_eq`).
* `t4r4_projB`, `t4r4_injB`: the projection to and the injection of a disc block, as
  sc-operators; `t4r4_sumOp`: finite sums.
* `t4r4_fam`: `κ ↦ ∑_{o,t} ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t`; **`t4r4_fam_isScFam`**:
  it is in the class `IsScFam n` (Theorem 2.55, `rp255_isScFam`); **`t4r4_fam_isRep`**: at a
  parameter where `b(κ, ·) = aComp` and `Ψ(κ, ·) = mtrans` on the pieces, it maps the
  representatives of `η` to those of `η ∘ N_κ`.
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

/-! ## 1. The coefficients -/

section Coef

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

variable (Nf) in
/-- The coefficient `discCut · (ρ ∘ Nf ∘ discPt_z) / (discCut ∘ mt)` jointly in `(κ, p)`. -/
def t4r4_a (ρ : X.S → ℝ) (z : X.S) (ε : ℝ) (z' : X.S) (ε' : ℝ) (q : ℂ × (ℝ × ℝ)) : ℝ :=
  discCut q.2 * ρ (t4r4_jm Nf z ε q) / discCut (t4r4_mt Nf z ε z' ε' q)

include hT hΛ hNf in
/-- **The coefficient times a cut-off in `κ` is smooth on `ℂ × ℝ²`.** -/
theorem t4r4_contDiff_χa {ρ : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯} {z : X.S} {ε : ℝ} {z' : X.S}
    {ε' : ℝ} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {κ₀ : ℂ} {r : ℝ}
    (hχs : tsupport χ ⊆ Metric.closedBall κ₀ r) (hr : Metric.closedBall κ₀ r ⊆ Λ)
    (htube : ∀ κ ∈ Metric.closedBall κ₀ r, ∀ κ' ∈ Metric.closedBall κ₀ r, ∀ p ∈ closedDisc,
      t4r4_jm Nf z ε (κ', p) ∈ tsupport ρ → t4r4_jm Nf z ε (κ, p) ∈ discSet z' ε') :
    ContDiff ℝ ∞ fun q : ℂ × (ℝ × ℝ) => χ q.1 * t4r4_a Nf ρ z ε z' ε' q := by
  set V := t4r4_U' Λ Nf z ε z' ε'
  have hVo : IsOpen V := t4r4_isOpen_U' hT hNf hΛ z ε z' ε'
  set Z := (tsupport χ ×ˢ closedDisc) ∩ t4r4_jm Nf z ε ⁻¹' tsupport (ρ : X.S → ℝ)
  have hZ : IsClosed Z :=
    (t4r4_jm_continuousOn hT hNf z ε fun q hq => hr (hχs hq.1)).preimage_isClosed_of_isClosed
      ((isClosed_tsupport χ).prod isCompact_closedDisc.isClosed) (isClosed_tsupport _)
  refine t4r4_contDiff_of_open_cover hVo hZ.isOpen_compl (fun q => ?_) ?_ fun q hq => ?_
  · by_cases hq : q ∈ Z
    · exact Or.inl ⟨⟨hr (hχs hq.1.1), mem_univ _⟩,
        htube q.1 (hχs hq.1.1) q.1 (hχs hq.1.1) q.2 hq.1.2 hq.2⟩
    · exact Or.inr hq
  · have hρjm : ContDiffOn ℝ ∞ (fun q => ρ (t4r4_jm Nf z ε q)) V := fun q hq =>
      (contMDiffAt_iff_contDiffAt.1 (ρ.contMDiff.contMDiffAt.comp q
        (t4r4_jm_contMDiffAt hT hNf z ε hq.1.1))).contDiffWithinAt
    exact (hχ.comp contDiff_fst).contDiffOn.mul
      ((((contDiff_discCut.comp contDiff_snd).contDiffOn.mul hρjm).div
        (contDiff_discCut.comp_contDiffOn ((t4r4_contDiffOn_mt hT hNf z ε z' ε').mono
          (t4r4_U'_sub z ε z' ε'))) fun q hq => (discCut_pos (t4r4_mt_mem_discD hq)).ne'))
  · by_cases h1 : q.1 ∈ tsupport χ
    · by_cases h2 : q.2 ∈ closedDisc
      · have h3 : t4r4_jm Nf z ε q ∉ tsupport (ρ : X.S → ℝ) := fun h => hq ⟨⟨h1, h2⟩, h⟩
        simp [t4r4_a, image_eq_zero_of_notMem_tsupport h3]
      · simp [t4r4_a, discCut_eq_zero h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]

/-- **The coefficient times the cut-off vanishes off the uniform compact set.** -/
lemma t4r4_χa_supp {ρ : X.S → ℝ} {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {χ : ℂ → ℝ} {κ₀ : ℂ}
    {r : ℝ} (hχs : tsupport χ ⊆ Metric.closedBall κ₀ r) (q : ℂ × (ℝ × ℝ))
    (hq : q.2 ∉ t4r4_K Nf κ₀ r z ε (tsupport ρ)) : χ q.1 * t4r4_a Nf ρ z ε z' ε' q = 0 := by
  by_cases h1 : χ q.1 = 0
  · rw [h1, zero_mul]
  by_cases h2 : q.2 ∈ closedDisc
  · have h3 : t4r4_jm Nf z ε q ∉ tsupport ρ := fun h =>
      hq (t4r4_mem_K (hχs (subset_tsupport _ h1)) h2 h)
    simp [t4r4_a, image_eq_zero_of_notMem_tsupport h3]
  · simp [t4r4_a, discCut_eq_zero h2]

variable {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
  (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hN in
/-- Where `χ = 1` the coefficient is `mCoef` of `N_κ`. -/
lemma t4r4_χa_eq {ρ : X.S → ℝ} {z : X.S} {ε : ℝ} {z' : X.S} {ε' : ℝ} {χ : ℂ → ℝ} {κ : ℂ}
    (hκ : κ ∈ Λ) (h1 : χ κ = 1) :
    (fun x => χ κ * t4r4_a Nf ρ z ε z' ε' (κ, x)) = mCoef (N κ) ρ z ε z' ε' := by
  funext x
  rw [h1, one_mul, t4r4_a, t4r4_mt_eq hN (q := (κ, x)) hκ, mCoef]
  simp only [t4r4_jm, hN κ hκ]

end Coef

/-! ## 2. Disc blocks as sc-operators -/

section Ops

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (δ h0 hmono) in
/-- The projection to the disc block `t`. -/
def t4r4_projB (t : SIx A) : ScOperator (blocks A δ h0 hmono) (Neck.Zs δ h0 hmono 3) where
  lvl _ := (ContinuousLinearMap.proj t).comp (ContinuousLinearMap.fst ℝ _ _)
  incl_comm _ _ := rfl

variable (δ h0 hmono) in
/-- The injection of the disc block `o`. -/
def t4r4_injB (o : SIx A) : ScOperator (Neck.Zs δ h0 hmono 3) (blocks A δ h0 hmono) where
  lvl n := (ContinuousLinearMap.inl ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun _ : SIx A => (Neck.Zs δ h0 hmono 3) n) o)
  incl_comm n x := by
    refine Prod.ext (funext fun o' => ?_) (funext fun jk => ?_)
    · change (Neck.Zs δ h0 hmono 3).incl n
          ((Pi.single o x : ∀ _ : SIx A, (Neck.Zs δ h0 hmono 3) (n + 1)) o') =
        (Pi.single o ((Neck.Zs δ h0 hmono 3).incl n x) : ∀ _ : SIx A, (Neck.Zs δ h0 hmono 3) n) o'
      by_cases h : o' = o
      · subst h; simp
      · simp [h]
    · change (Neck.scCylC δ h0 hmono).incl n 0 = 0
      exact map_zero _

lemma t4r4_injB_apply (o : SIx A) (x : (Neck.Zs δ h0 hmono 3) 0) (o' : SIx A) :
    (t4r4_injB δ h0 hmono o 0 x).1 o' =
      (Pi.single o x : ∀ _ : SIx A, (Neck.Zs δ h0 hmono 3) 0) o' := rfl

/-- **The sum `∑_{k < N} T_k` of finitely many sc-operators.** -/
def t4r4_sumOp {Y₁ Y₂ : ScBanach} : (n : ℕ) → (Fin n → ScOperator Y₁ Y₂) → ScOperator Y₁ Y₂
  | 0, _ => ScOperator.zeroOp Y₁ Y₂
  | n + 1, T => t4r4_sumOp n (fun k => T k.castSucc) + T (Fin.last n)

lemma t4r4_sumOp_apply {Y₁ Y₂ : ScBanach} : ∀ (n : ℕ) (T : Fin n → ScOperator Y₁ Y₂) (l : ℕ)
    (x : Y₁ l), t4r4_sumOp n T l x = ∑ k, T k l x
  | 0, _, _, _ => rfl
  | n + 1, T, l, x => by
    rw [Fin.sum_univ_castSucc, ← t4r4_sumOp_apply n (fun k => T k.castSucc) l x]
    rfl

theorem t4r4_isScFam_sum {Y₁ Y₂ : ScBanach} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (n : ℕ) {B : Set W} : ∀ (N : ℕ) {T : Fin N → W → ScOperator Y₁ Y₂},
    (∀ k, IsScFam n W Y₁ Y₂ B (T k)) → IsScFam n W Y₁ Y₂ B (fun a => t4r4_sumOp N fun k => T k a)
  | 0, _, _ => isScFam_const n B (ScOperator.zeroOp Y₁ Y₂)
  | N + 1, _, h => (t4r4_isScFam_sum n N fun k => h k.castSucc).add (h (Fin.last N))

end Ops

/-! ## 3. The family on the blocks -/

section Fam

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} (A : SectionAtlas (E := E) X u)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ)} (hK : ∀ i j, IsCompact (K i j))
  (hKs : ∀ i j, K i j ⊆ openStrip) (b : SIx A → SIx A → ℂ × (ℝ × ℝ) → ℝ)
  (Ψ : Fin A.nd → Fin A.nd → ℂ × (ℝ × ℝ) → ℝ × ℝ)

/-- One term `ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t`. -/
def t4r4_G (ot : SIx A × SIx A) (κ : ℂ) : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  (t4r4_injB δ h0 hmono ot.1).comp
    ((rp255_core (hK ot.1.1 ot.2.1) (hKs ot.1.1 ot.2.1) 3 δ h0 hmono (b ot.1 ot.2)
      (Ψ ot.1.1 ot.2.1) κ).comp (t4r4_projB δ h0 hmono ot.2))

/-- **The family `κ ↦ ∑_{o,t} ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t` on the blocks.** -/
def t4r4_fam (κ : ℂ) : ScOperator (blocks A δ h0 hmono) (blocks A δ h0 hmono) :=
  t4r4_sumOp (Fintype.card (SIx A × SIx A)) fun k =>
    t4r4_G A δ h0 hmono hK hKs b Ψ ((Fintype.equivFin (SIx A × SIx A)).symm k) κ

lemma t4r4_fam_apply (κ : ℂ) (v : (blocks A δ h0 hmono) 0) (o : SIx A) :
    (t4r4_fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 o =
      ∑ t, rp255_core (hK o.1 t.1) (hKs o.1 t.1) 3 δ h0 hmono (b o t) (Ψ o.1 t.1) κ 0 (v.1 t) := by
  change t4r4_projB δ h0 hmono o 0 (t4r4_fam A δ h0 hmono hK hKs b Ψ κ 0 v) = _
  rw [t4r4_fam, t4r4_sumOp_apply, map_sum, Equiv.sum_comp (Fintype.equivFin (SIx A × SIx A)).symm
    (fun ot => t4r4_projB δ h0 hmono o 0 (t4r4_G A δ h0 hmono hK hKs b Ψ ot κ 0 v)),
    Fintype.sum_prod_type]
  have e : ∀ o' t, t4r4_projB δ h0 hmono o 0 (t4r4_G A δ h0 hmono hK hKs b Ψ (o', t) κ 0 v) =
      (Pi.single o' (rp255_core (hK o'.1 t.1) (hKs o'.1 t.1) 3 δ h0 hmono (b o' t) (Ψ o'.1 t.1) κ
        0 (v.1 t)) : ∀ _ : SIx A, (Neck.Zs δ h0 hmono 3) 0) o := fun o' t => rfl
  simp only [e, Pi.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  simp


/-- **The family is in the class `IsScFam n`** on `B` when every term satisfies the hypotheses
of Theorem 2.55 there. -/
theorem t4r4_fam_isScFam {B : Set ℂ}
    (hyp : ∀ o t, rp255_Hyp (K o.1 t.1) B (b o t) (Ψ o.1 t.1)) (n : ℕ) :
    IsScFam n ℂ (blocks A δ h0 hmono) (blocks A δ h0 hmono) B
      (t4r4_fam A δ h0 hmono hK hKs b Ψ) :=
  t4r4_isScFam_sum n _ fun _ =>
    (rp255_isScFam (hK _ _) (hKs _ _) 3 δ h0 hmono n (hyp _ _)).sandwich _ _

variable {A δ h0 hmono hK hKs b Ψ}
variable (hT : ChartsOnto X) {q : Q} (hu : ∀ x, u x = q)
  {ρ : SmoothPartitionOfUnity (Fin A.nd) 𝓘(ℝ, E2) X.S univ}
  (hρ : ∀ j, tsupport (ρ j) ⊆ discSet (A.center j) (A.ε j))

include hT hu hρ in
/-- **At a parameter where `b(κ, ·) = aComp` and `Ψ(κ, ·)` is the transition on the pieces, the
family maps the representatives of `η` to those of `η ∘ N`.** -/
theorem t4r4_fam_isRep (hnn : IsEmpty (Fin A.nn)) {Nκ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    {κ : ℂ} (hb : ∀ o t, ContDiff ℝ ∞ (fun x => b o t (κ, x)) ∧
      tsupport (fun x => b o t (κ, x)) ⊆ K o.1 t.1)
    (hcond : ∀ i j, rp255_Cond (K i j) fun x => Ψ i j (κ, x))
    (hbeq : ∀ o t, (fun x => b o t (κ, x)) = aComp Nκ A (fun j => ρ j) o t)
    (hsub : ∀ i j, pieceK ((ρ j : X.S → ℝ) ∘ Nκ) (A.center i) (A.ε i) ⊆ K i j)
    (hψ : ∀ i j, ∀ p ∈ pieceK ((ρ j : X.S → ℝ) ∘ Nκ) (A.center i) (A.ε i),
      Ψ i j (κ, p) = mtrans Nκ (A.center i) (A.ε i) (A.center j) (A.ε j) p)
    {η : Section E X} {v : (blocks A δ h0 hmono) 0} (hv : IsRep η v) :
    IsRep (A := A) (η ∘ Nκ) (t4r4_fam A δ h0 hmono hK hKs b Ψ κ 0 v) := by
  refine ⟨fun i k => ?_, fun j => isEmptyElim j⟩
  let D' : Fin A.nd → Fin A.nd → ChartChange := fun i j =>
    { K := pieceK ((ρ j : X.S → ℝ) ∘ Nκ) (A.center i) (A.ε i)
      ψ := fun x => Ψ i j (κ, x)
      isCompact := isCompact_pieceK hT _ _ _
      sub := fun p hp => closedDisc_sub hp.1
      smooth := (hcond i j).1
      injOn := (hcond i j).2.1.mono (hsub i j)
      det_ne := fun p hp => (hcond i j).2.2.1 p (hsub i j hp)
      mapsTo := (hcond i j).2.2.2.mono_left (hsub i j) }
  have hd := Neck.δ_nonneg δ h0 hmono 0
  have hval : (H.val (discBlock (t4r4_fam A δ h0 hmono hK hKs b Ψ κ 0 v) i k) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => ∑ t, (valCLM (3 + 0) hd
        (rp255_core (hK i t.1) (hKs i t.1) 3 δ h0 hmono (b (i, k) t) (Ψ i t.1) κ 0 (v.1 t)) :
          ℝ × ℝ → ℝ) x := by
    have e : valCLM (3 + 0) hd ((t4r4_fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 (i, k)) =
        ∑ t, valCLM (3 + 0) hd (rp255_core (hK i t.1) (hKs i t.1) 3 δ h0 hmono (b (i, k) t)
          (Ψ i t.1) κ 0 (v.1 t)) := by
      rw [t4r4_fam_apply]
      exact map_sum (valCLM (3 + 0) hd) _ _
    change (valCLM (3 + 0) hd ((t4r4_fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 (i, k)) :
      ℝ × ℝ → ℝ) =ᵐ[cyl] _
    rw [e]
    exact Lp.coeFn_fun_finsetSum _ _
  have h2 : ∀ t : SIx A, (valCLM (3 + 0) hd
      (rp255_core (hK i t.1) (hKs i t.1) 3 δ h0 hmono (b (i, k) t) (Ψ i t.1) κ 0 (v.1 t)) :
        ℝ × ℝ → ℝ) =ᵐ[cyl] fun x => b (i, k) t (κ, x) * valCLM (3 + 0) hd (v.1 t) (Ψ i t.1 (κ, x)) :=
    fun t => rp255_coeFn_opH (hK i t.1) (hKs i t.1) (K := K i t.1) ⟨hb (i, k) t, hcond i t.1⟩
      hd hd (v.1 t)
  have h3 : ∀ t : SIx A, (fun x => b (i, k) t (κ, x) * valCLM (3 + 0) hd (v.1 t) (Ψ i t.1 (κ, x)))
      =ᵐ[cyl] fun x => b (i, k) t (κ, x) * discRep A t.1 t.2 η (Ψ i t.1 (κ, x)) :=
    fun t => ChartChange.comp_congr (D := rp255_cc (hK i t.1) (hKs i t.1) (hcond i t.1))
      (hb (i, k) t).2 (hv.1 t.1 t.2)
  filter_upwards [hval, ae_all_iff.2 h2, ae_all_iff.2 h3] with x hx1 hx2 hx3
  rw [hx1]
  have hsum := comp_piece_sum hT hu hρ (D := D') (fun i j => rfl) (fun i j p hp => hψ i j p hp)
    i k η x
  rw [← hsum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hx2 t, hx3 t, ← hbeq (i, k) t]

end Fam

end GWMemoir

import GWMemoir.Torus4ZQ1

/-!
# The pull-back of `(0,1)`-forms through a smooth family of diffeomorphisms: the family on the
fibre blocks

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6 (Theorem 2.55, p. 56)
and §3.3 (Lemma 3.17, pp. 72–74), for the fibres: the family form of Theorem 2.55 for the pull-back
`ξ ↦ (ξ ∘ N_κ) · dN_κ` of forms by a smooth family `N_κ = Nf(κ, ·)` of diffeomorphisms of `S`
(constant map, no nodes, charts onto `ℝ²`).

The coefficient of the pull-back of the sections (`t4r4_a`, `GWMemoir.Torus4GlobR4c`) is multiplied
by the entries of the Jacobian of the chart expression `φ_{z'} ∘ N_κ ∘ φ_z⁻¹`, jointly smooth in
`(κ, p)` (`zqJf`, `zq_contDiffOn_Jf`); the product with the cut-off `χ(κ)` is smooth on
`ℂ × ℝ²` (`zq_contDiff_b`).  The family is `κ ↦ ∑_{o,t} ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t`
on the fibre blocks `H^{2+m,δ_m}` (`zq_fam`):

* `zq_fam_isScFam`: it is in the class `IsScFam n` for every `n` (Theorem 2.55, `rp255_isScFam`);
* `zq_fam_isRep`: at a parameter where `b(κ, ·)` is the coefficient `zqA` of `N_κ` and `Ψ(κ, ·)` the
  transition on the pieces, it maps the representatives of `ξ` to those of `N_κ^* ξ`;
* **`zq_exists_formFam`**: near every `κ₀ ∈ Λ`, a family of sc-operators of the fibre blocks in
  the class `IsScFam n` for every `n`, mapping the representatives of `ξ` to those of `N_κ^* ξ`.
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

/-! ## 1. The joint Jacobian -/

section Jac

/-- A smooth function vanishing off a closed set `Z`, times a function smooth on an open set
containing `Z`, is smooth. -/
lemma zq_contDiff_mul {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {c f : G → ℝ}
    {Z U : Set G} (hc : ContDiff ℝ ∞ c) (hcZ : ∀ x ∉ Z, c x = 0) (hZ : IsClosed Z)
    (hU : IsOpen U) (hZU : Z ⊆ U) (hf : ContDiffOn ℝ ∞ f U) : ContDiff ℝ ∞ fun x => c x * f x := by
  refine t4r4_contDiff_of_open_cover hU hZ.isOpen_compl (fun x => ?_) (hc.contDiffOn.mul hf)
    fun x hx => by simp [hcZ x hx]
  by_cases h : x ∈ Z
  · exact Or.inl (hZU h)
  · exact Or.inr h

variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X)
variable {Λ : Set ℂ} {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

variable (Nf) in
/-- **The joint Jacobian entry** `(d, d')` of `φ_{z'} ∘ N_κ ∘ φ_z⁻¹` at the point of the strip. -/
def zqJf (z : X.S) (ε : ℝ) (z' : X.S) (d d' : Fin 2) (q : ℂ × (ℝ × ℝ)) : ℝ :=
  (fderiv ℝ (fun w => extChartAt 𝓘(ℝ, E2) z' (Nf (q.1, (extChartAt 𝓘(ℝ, E2) z).symm w)))
    (X.place z ε q.2) (EuclideanSpace.single d 1)) d'

include hT hNf in
/-- **The joint Jacobian is smooth** where the transition is defined. -/
lemma zq_contDiffOn_Jf (z : X.S) (ε : ℝ) (z' : X.S) (d d' : Fin 2) :
    ContDiffOn ℝ ∞ (zqJf Nf z ε z' d d') (t4r4_U Λ Nf z ε z') := by
  intro q hq
  refine ContDiffAt.contDiffWithinAt ?_
  set f : ℂ × (ℝ × ℝ) → E2 → E2 := fun q' w =>
    extChartAt 𝓘(ℝ, E2) z' (Nf (q'.1, (extChartAt 𝓘(ℝ, E2) z).symm w)) with hfdef
  have hw : X.place z ε q.2 ∈ (extChartAt 𝓘(ℝ, E2) z).target := by rw [hT z]; exact mem_univ _
  have hsymm : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (extChartAt 𝓘(ℝ, E2) z).symm
      (X.place z ε q.2) := by
    have h := contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E2)) (n := ∞) z
    refine (h _ hw).contMDiffAt ?_
    rw [hT z]; exact Filter.univ_mem
  have h1 : ContMDiffAt 𝓘(ℝ, (ℂ × (ℝ × ℝ)) × E2) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun P : (ℂ × (ℝ × ℝ)) × E2 => (P.1.1, (extChartAt 𝓘(ℝ, E2) z).symm P.2))
      (q, X.place z ε q.2) :=
    ((contDiff_fst.comp contDiff_fst).contMDiff.contMDiffAt).prodMk
      (ContMDiffAt.comp (x := (q, X.place z ε q.2)) (f := Prod.snd) hsymm
        contDiff_snd.contMDiff.contMDiffAt)
  have h2 : ContMDiffAt 𝓘(ℝ, (ℂ × (ℝ × ℝ)) × E2) 𝓘(ℝ, E2) ∞
      (fun P : (ℂ × (ℝ × ℝ)) × E2 => Nf (P.1.1, (extChartAt 𝓘(ℝ, E2) z).symm P.2))
      (q, X.place z ε q.2) :=
    ContMDiffAt.comp (x := (q, X.place z ε q.2))
      (f := fun P : (ℂ × (ℝ × ℝ)) × E2 => (P.1.1, (extChartAt 𝓘(ℝ, E2) z).symm P.2))
      (hNf q.1 hq.1.1 _) h1
  have hsrc : Nf (q.1, (extChartAt 𝓘(ℝ, E2) z).symm (X.place z ε q.2)) ∈
      (chartAt E2 z').source := by
    rw [← extChartAt_source 𝓘(ℝ, E2)]; exact hq.2
  have h3 : ContMDiffAt 𝓘(ℝ, (ℂ × (ℝ × ℝ)) × E2) 𝓘(ℝ, E2) ∞ (Function.uncurry f)
      (q, X.place z ε q.2) :=
    ContMDiffAt.comp (x := (q, X.place z ε q.2))
      (f := fun P : (ℂ × (ℝ × ℝ)) × E2 => Nf (P.1.1, (extChartAt 𝓘(ℝ, E2) z).symm P.2))
      (contMDiffAt_extChartAt' hsrc) h2
  have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (q, X.place z ε q.2) :=
    contMDiffAt_iff_contDiffAt.1 h3
  have hg : ContDiffAt ℝ ∞ (fun q' : ℂ × (ℝ × ℝ) => X.place z ε q'.2) q :=
    ((contDiff_place z ε).comp contDiff_snd).contDiffAt
  have hD := ContDiffAt.fderiv (f := f) (g := fun q' => X.place z ε q'.2) hf hg
    (by simp)
  exact (EuclideanSpace.proj d' : E2 →L[ℝ] ℝ).contDiff.contDiffAt.comp q
    (hD.clm_apply contDiffAt_const)

variable {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
  (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hN in
/-- At `κ ∈ Λ` the joint Jacobian entry is the Jacobian entry of `N_κ`. -/
lemma zqJf_eq {z : X.S} {ε : ℝ} {z' : X.S} {d d' : Fin 2} {κ : ℂ} (hκ : κ ∈ Λ) (p : ℝ × ℝ) :
    zqJf Nf z ε z' d d' (κ, p) = zqJac (N κ) z ε z' d d' p := by
  have e : zqG (N κ) z z' = fun w => extChartAt 𝓘(ℝ, E2) z' (Nf (κ,
      (extChartAt 𝓘(ℝ, E2) z).symm w)) := by
    funext w
    simp only [zqG, hN κ hκ]
  simp only [zqJf, zqJac, e]

end Jac

/-! ## 2. The coefficients of the family -/

section Coef

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hT : ChartsOnto X) {u : X.S → Q}
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))

variable (Nf) in
/-- **The coefficients of the family** `χ(κ) · t4r4_a · J_{d d'}` on the diagonal of the
coordinates of `E`. -/
def zqB (A : SectionAtlas (E := E) X u) (χ : ℂ → ℝ) (ρ : Fin A.nd → X.S → ℝ) (o t : Ix A)
    (q : ℂ × (ℝ × ℝ)) : ℝ :=
  if o.2.2 = t.2.2 then
    χ q.1 * t4r4_a Nf (ρ t.1) (A.center o.1) (A.ε o.1) (A.center t.1) (A.ε t.1) q *
      zqJf Nf (A.center o.1) (A.ε o.1) (A.center t.1) o.2.1 t.2.1 q
  else 0

include hT hΛ hNf in
/-- **The coefficient times the cut-off and the Jacobian entry is smooth on `ℂ × ℝ²`.** -/
theorem zq_contDiff_χaJ {ρ : C^∞⟮𝓘(ℝ, E2), X.S; 𝓘(ℝ), ℝ⟯} {z : X.S} {ε : ℝ} {z' : X.S}
    {ε' : ℝ} {d d' : Fin 2} {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) {κ₀ : ℂ} {r : ℝ}
    (hχs : tsupport χ ⊆ Metric.closedBall κ₀ r) (hr : Metric.closedBall κ₀ r ⊆ Λ)
    (htube : ∀ κ ∈ Metric.closedBall κ₀ r, ∀ κ' ∈ Metric.closedBall κ₀ r, ∀ p ∈ closedDisc,
      t4r4_jm Nf z ε (κ', p) ∈ tsupport ρ → t4r4_jm Nf z ε (κ, p) ∈ discSet z' ε') :
    ContDiff ℝ ∞ fun q : ℂ × (ℝ × ℝ) =>
      χ q.1 * t4r4_a Nf ρ z ε z' ε' q * zqJf Nf z ε z' d d' q := by
  set V := t4r4_U' Λ Nf z ε z' ε'
  have hVo : IsOpen V := t4r4_isOpen_U' hT hNf hΛ z ε z' ε'
  set Z := (tsupport χ ×ˢ closedDisc) ∩ t4r4_jm Nf z ε ⁻¹' tsupport (ρ : X.S → ℝ)
  have hZ : IsClosed Z :=
    (t4r4_jm_continuousOn hT hNf z ε fun q hq => hr (hχs hq.1)).preimage_isClosed_of_isClosed
      ((isClosed_tsupport χ).prod isCompact_closedDisc.isClosed) (isClosed_tsupport _)
  have hZV : Z ⊆ V := fun q hq =>
    ⟨⟨hr (hχs hq.1.1), mem_univ _⟩, htube q.1 (hχs hq.1.1) q.1 (hχs hq.1.1) q.2 hq.1.2 hq.2⟩
  have hcZ : ∀ q ∉ Z, χ q.1 * t4r4_a Nf ρ z ε z' ε' q = 0 := fun q hq => by
    by_cases h1 : q.1 ∈ tsupport χ
    · by_cases h2 : q.2 ∈ closedDisc
      · have h3 : t4r4_jm Nf z ε q ∉ tsupport (ρ : X.S → ℝ) := fun h => hq ⟨⟨h1, h2⟩, h⟩
        simp [t4r4_a, image_eq_zero_of_notMem_tsupport h3]
      · simp [t4r4_a, discCut_eq_zero h2]
    · simp [image_eq_zero_of_notMem_tsupport h1]
  exact zq_contDiff_mul (t4r4_contDiff_χa hT hΛ hNf hχ hχs hr htube) hcZ hZ hVo hZV
    ((zq_contDiffOn_Jf hT hNf z ε z' d d').mono (t4r4_U'_sub z ε z' ε'))

variable {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
  (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hN in
/-- Where `χ = 1` the coefficient is `zqA` of `N_κ`. -/
lemma zqB_eq (A : SectionAtlas (E := E) X u) {χ : ℂ → ℝ} (ρ : Fin A.nd → X.S → ℝ) (o t : Ix A)
    {κ : ℂ} (hκ : κ ∈ Λ) (h1 : χ κ = 1) :
    (fun x => zqB Nf A χ ρ o t (κ, x)) = zqA (N κ) A ρ o t := by
  funext x
  simp only [zqB, zqA]
  split_ifs
  · have e := congrFun (t4r4_χa_eq hN (ρ := ρ t.1) (z := A.center o.1) (ε := A.ε o.1)
      (z' := A.center t.1) (ε' := A.ε t.1) hκ h1) x
    rw [e, zqJf_eq hN hκ x]
    rfl
  · rfl

end Coef

/-! ## 3. Disc blocks of the fibre as sc-operators, and the family -/

section Ops

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} {u : X.S → Q} {A : SectionAtlas (E := E) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

variable (δ h0 hmono) in
/-- The projection to the disc block `t` of the fibre. -/
def zq_projF (t : Ix A) : ScOperator (fibreBlocks A δ h0 hmono) (Neck.Zs δ h0 hmono 2) where
  lvl _ := (ContinuousLinearMap.proj t).comp (ContinuousLinearMap.fst ℝ _ _)
  incl_comm _ _ := rfl

variable (δ h0 hmono) in
/-- The injection of the disc block `o` of the fibre. -/
def zq_injF (o : Ix A) : ScOperator (Neck.Zs δ h0 hmono 2) (fibreBlocks A δ h0 hmono) where
  lvl n := (ContinuousLinearMap.inl ℝ _ _).comp
    (ContinuousLinearMap.single ℝ (fun _ : Ix A => (Neck.Zs δ h0 hmono 2) n) o)
  incl_comm n x := by
    refine Prod.ext (funext fun o' => ?_) (funext fun jk => ?_)
    · change (Neck.Zs δ h0 hmono 2).incl n
          ((Pi.single o x : ∀ _ : Ix A, (Neck.Zs δ h0 hmono 2) (n + 1)) o') =
        (Pi.single o ((Neck.Zs δ h0 hmono 2).incl n x) : ∀ _ : Ix A, (Neck.Zs δ h0 hmono 2) n) o'
      by_cases h : o' = o
      · subst h; simp
      · simp [h]
    · change (Neck.scCylOff 2 δ h0 hmono).incl n 0 = 0
      exact map_zero _

variable (A δ h0 hmono)
variable {K : Fin A.nd → Fin A.nd → Set (ℝ × ℝ)} (hK : ∀ i j, IsCompact (K i j))
  (hKs : ∀ i j, K i j ⊆ openStrip) (b : Ix A → Ix A → ℂ × (ℝ × ℝ) → ℝ)
  (Ψ : Fin A.nd → Fin A.nd → ℂ × (ℝ × ℝ) → ℝ × ℝ)

/-- One term `ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t`. -/
def zq_G (ot : Ix A × Ix A) (κ : ℂ) :
    ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  (zq_injF δ h0 hmono ot.1).comp
    ((rp255_core (hK ot.1.1 ot.2.1) (hKs ot.1.1 ot.2.1) 2 δ h0 hmono (b ot.1 ot.2)
      (Ψ ot.1.1 ot.2.1) κ).comp (zq_projF δ h0 hmono ot.2))

/-- **The family `κ ↦ ∑_{o,t} ι_o ∘ rp255_core(b_{o,t}, Ψ_{o,t})(κ) ∘ π_t` on the fibre
blocks.** -/
def zq_fam (κ : ℂ) : ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) :=
  t4r4_sumOp (Fintype.card (Ix A × Ix A)) fun k =>
    zq_G A δ h0 hmono hK hKs b Ψ ((Fintype.equivFin (Ix A × Ix A)).symm k) κ

lemma zq_fam_apply (κ : ℂ) (v : (fibreBlocks A δ h0 hmono) 0) (o : Ix A) :
    (zq_fam A δ h0 hmono hK hKs b Ψ κ 0 v).1 o =
      ∑ t, rp255_core (hK o.1 t.1) (hKs o.1 t.1) 2 δ h0 hmono (b o t) (Ψ o.1 t.1) κ 0
        (v.1 t) := by
  change zq_projF δ h0 hmono o 0 (zq_fam A δ h0 hmono hK hKs b Ψ κ 0 v) = _
  rw [zq_fam, t4r4_sumOp_apply, map_sum, Equiv.sum_comp (Fintype.equivFin (Ix A × Ix A)).symm
    (fun ot => zq_projF δ h0 hmono o 0 (zq_G A δ h0 hmono hK hKs b Ψ ot κ 0 v)),
    Fintype.sum_prod_type]
  have e : ∀ o' t, zq_projF δ h0 hmono o 0 (zq_G A δ h0 hmono hK hKs b Ψ (o', t) κ 0 v) =
      (Pi.single o' (rp255_core (hK o'.1 t.1) (hKs o'.1 t.1) 2 δ h0 hmono (b o' t) (Ψ o'.1 t.1)
        κ 0 (v.1 t)) : ∀ _ : Ix A, (Neck.Zs δ h0 hmono 2) 0) o := fun o' t => rfl
  simp only [e, Pi.single_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **The family is in the class `IsScFam n`** on `B` when every term satisfies the hypotheses
of Theorem 2.55 there. -/
theorem zq_fam_isScFam {B : Set ℂ}
    (hyp : ∀ o t, rp255_Hyp (K o.1 t.1) B (b o t) (Ψ o.1 t.1)) (n : ℕ) :
    IsScFam n ℂ (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) B
      (zq_fam A δ h0 hmono hK hKs b Ψ) :=
  t4r4_isScFam_sum n _ fun _ =>
    (rp255_isScFam (hK _ _) (hKs _ _) 2 δ h0 hmono n (hyp _ _)).sandwich _ _

end Ops

/-! ## 4. The family on representatives -/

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
/-- **At a parameter where `b(κ, ·) = zqA` and `Ψ(κ, ·)` is the transition on the pieces, the
family maps the representatives of `ξ` to those of `N^*ξ`.** -/
theorem zq_fam_isRep (hnn : IsEmpty (Fin A.nn)) {Nκ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞}
    {κ : ℂ} (hb : ∀ o t, ContDiff ℝ ∞ (fun x => b o t (κ, x)) ∧
      tsupport (fun x => b o t (κ, x)) ⊆ K o.1 t.1)
    (hcond : ∀ i j, rp255_Cond (K i j) fun x => Ψ i j (κ, x))
    (hbeq : ∀ o t, (fun x => b o t (κ, x)) = zqA Nκ A (fun j => ρ j) o t)
    (hψ : ∀ i j, ∀ p ∈ pieceK ((ρ j : X.S → ℝ) ∘ Nκ) (A.center i) (A.ε i),
      Ψ i j (κ, p) = mtrans Nκ (A.center i) (A.ε i) (A.center j) (A.ε j) p)
    {ξ : Form E X} {v : (fibreBlocks A δ h0 hmono) 0} (hv : IsFormRep ξ v) :
    IsFormRep (A := A) (zqPull Nκ ξ) (zq_fam A δ h0 hmono hK hKs b Ψ κ 0 v) := by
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
  rw [hx1, ← zq_piece_sum hT hu hρ (N := Nκ) i d k ξ x]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hx2 t, hx3 t]
  have hb' : b (i, d, k) t (κ, x) = zqA Nκ A (fun j => ρ j) (i, d, k) t x :=
    congrFun (hbeq (i, d, k) t) x
  by_cases hp : x ∈ pieceK ((ρ t.1 : X.S → ℝ) ∘ Nκ) (A.center i) (A.ε i)
  · rw [hb', hψ i t.1 x hp]
  · have h0 : zqA Nκ A (fun j => ρ j) (i, d, k) t x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        hp (tsupport_zqA hT Nκ A (fun j => (ρ j : X.S → ℝ)) (i, d, k) t h)
    rw [hb', h0, zero_mul, zero_mul]

end Rep

/-! ## 5. The family near `κ₀` -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable {m : ℕ} {X : NodalSurface m} (hX : X.nodes = ∅) (hT : ChartsOnto X) {q : Q}
  {u : X.S → Q} (hu : ∀ x, u x = q)
variable {Λ : Set ℂ} (hΛ : IsOpen Λ) {Nf : ℂ × X.S → X.S}
  (hNf : ∀ κ ∈ Λ, ∀ y, ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ Nf (κ, y))
  {N : ℂ → Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) X.S X.S ∞} (hN : ∀ κ ∈ Λ, ∀ y, N κ y = Nf (κ, y))

include hX hT hu hΛ hNf hN in
/-- **The family form of Theorem 2.55 for the pull-back of `(0,1)`-forms**: near every `κ₀ ∈ Λ`,
a family of sc-operators of the fibre blocks in the class `IsScFam n` for every `n`, mapping the
representatives of `ξ` to those of `N_κ^* ξ = (ξ ∘ N_κ) · dN_κ`. -/
theorem zq_exists_formFam (A : SectionAtlas (E := E) X u) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0)
    (hmono : StrictMono δ) {κ₀ : ℂ} (hκ₀ : κ₀ ∈ Λ) :
    ∃ B : Set ℂ, IsOpen B ∧ κ₀ ∈ B ∧ B ⊆ Λ ∧
      ∃ F : ℂ → ScOperator (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono),
        (∀ n, IsScFam n ℂ (fibreBlocks A δ h0 hmono) (fibreBlocks A δ h0 hmono) B F) ∧
        ∀ κ ∈ B, ∀ (ξ : Form E X) (v : (fibreBlocks A δ h0 hmono) 0), IsFormRep ξ v →
          IsFormRep (A := A) (zqPull (N κ) ξ) (F κ 0 v) := by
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
  set b := zqB Nf A χ (fun j => ρ j) with hbdef
  have hyp : ∀ o t, rp255_Hyp (K o.1 t.1) B (b o t) (Ψ o.1 t.1) := fun o t =>
    { isOpen := Metric.isOpen_ball
      smooth_b := by
        by_cases h : o.2.2 = t.2.2
        · have e : b o t = fun q => χ q.1 * t4r4_a Nf (ρ t.1) (A.center o.1) (A.ε o.1)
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
  have hsub : ∀ i j, pieceK ((ρ j : X.S → ℝ) ∘ N κ) (A.center i) (A.ε i) ⊆ K i j :=
    fun i j p hp => by
      have h2 := hp.2
      rw [mem_preimage, tsupport_comp_N] at h2
      refine t4r4_mem_K (hBr hκ) hp.1 ?_
      change Nf (κ, X.discPt (A.center i) (A.ε i) p) ∈ _
      rw [← hN κ hκΛ]
      exact h2
  refine zq_fam_isRep hT hu hρ' (isEmpty_neck_of_nodes_empty hX A) (Nκ := N κ)
    (fun o t => ⟨rp255_contDiff_slice (hyp o t).smooth_b κ,
      rp255_tsupport_slice (hK _ _).isClosed (hyp o t).supp_b κ⟩)
    (fun i j => t4r4_cond hT hN (A.ε_pos _).ne' (A.ε_pos _).ne' (hΨ _ _) (hO _ _) (hOU _ _)
      (hΨO _ _) fun p hp => hCO _ _ ⟨hBr hκ, hp⟩)
    (fun o t => zqB_eq hN A (fun j => ρ j) o t hκΛ (hχ1 κ hκ)) (fun i j p hp => ?_) hv
  rw [hΨO i j _ (hCO i j ⟨hBr hκ, hsub i j hp⟩), t4r4_mt_eq hN hκΛ]

end Main

end GWMemoir

import SFT.Perturbation.InductionPiecesNear
import SFT.Perturbation.InductionPartGood
import SFT.Perturbation.InductionCollarIso
import SFT.Perturbation.InductionTheorem

/-!
# The solutions of the collar formula near a product of solutions

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 12.3, 13 and 18; blueprint for the consistent perturbations, D1.8.

**`collarSolutions_of`**: let `Λ` be given by the collar formula near a product of solutions `p`. For `α` near `p` (with at least two floors if the class is connected) and `t ∈ [0, 1]`: there is `e` with `Λ(α, e) > 0` and `∂̄α = t e` if and only if `(α, t)` is a product of solutions (`CollarSolutions`).

*Hypotheses*: the product formula near `p` (`ProductFormulaNear`); existence and uniqueness of the functor given by the collar formula (`CollarExists`, `CollarUnique`); `2 ≤ n`, which is used for the exponential decay on long necks.

*The proof.* "→": the pieces of `α` are near parts of `p` in the norm of the polyfold (`piecesNear_of_collar'`), and the parts of `p` are solutions (`mem_sols_of_pieces`); so the pieces of `α` lie in the open sets `U_c` of their classes, and the product formula shows that `e` vanishes on the trivial cylinders and that all factors are positive. "←": for `t ≠ 0` take `e = t⁻¹ ∂̄α` in the product formula; for `t = 0` the building is holomorphic, and every `e` with `Λ(α, e) > 0` will do.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Filter Topology Function
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.GroupoidalCategory Polyfold.SBLocalization

noncomputable section

namespace SFT

open NodedSurface SFT.Perturbation ChartData StrongPolyfoldBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} [T2Space Q] {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q]
  {R : CRRep δ} {𝒟 : BClass H → ClassData δ} {a : BClass H}

/-- **A building whose pieces are solutions**, and which is holomorphic on its trivial cylinders, is a solution, if its class satisfies (I1)–(I6). -/
theorem mem_sols_of_pieces {y : Building H 3 (δ.δ 0).δ} {t : ℝ} (hy : IsGood R stdRho 𝒟 y.cls) (hcyl : y.CylHolomorphic) (hp : ∀ b : y.floorPieces, (buildingClass δ (y.piece b), t) ∈ (𝒟 (y.piece b).cls).sols) : (buildingClass δ y, t) ∈ (𝒟 y.cls).sols := by
  by_cases hct : y.cls.IsConn ∧ y.data.top = 0
  · obtain ⟨hc, ht⟩ := hct
    let b₀ : y.floorPieces := Classical.arbitrary _
    obtain ⟨f, -⟩ := Building.exists_pieceIso hc ht b₀
    have h := hp b₀
    rwa [Building.cls_piece_eq _ hc ht b₀, buildingClass_eq.2 ⟨f⟩] at h
  · have h1 : (buildingClass δ y, t) ∈ prodSols 𝒟 y.cls := mem_prodSols.2 ⟨rfl, fun hc => Nat.one_le_iff_ne_zero.2 fun ht => hct ⟨hc, ht⟩, hcyl, hp⟩
    by_cases hc : y.cls.IsConn
    · rw [← hy.sols_conn hc] at h1; exact h1.1
    · rwa [hy.sols_not hc]

omit [CompactSpace Q] in
/-- A building with holomorphic trivial cylinders and holomorphic pieces is holomorphic. -/
theorem cr_eq_zero_of_pieces {α : Building H 3 (δ.δ 0).δ} (hcyl : α.CylHolomorphic) (h : ∀ c : α.floorPieces, (α.piece c).cr = 0) : α.cr = 0 := Building.Forms.ext_eval fun x v => by
  by_cases hx : α.data.IsTrivialCyl x
  · exact congrArg (fun L : E2 →L[ℝ] ℝ × E => L v) (hcyl x hx)
  · obtain ⟨c, hc⟩ := Building.exists_pieceSet hx
    obtain ⟨y, rfl⟩ : ∃ y, α.pieceIncl c y = x := ⟨⟨x, hc⟩, rfl⟩
    rw [← Building.resForm_eval, Building.resForm_cr, h c]; rfl

/-- **A solution of the product formula is a product of solutions**, if the pieces lie in the sets `U_c`. -/
theorem mem_prodSols_of_product {α : Building H 3 (δ.δ 0).δ} (hα : α.cls = a) (ht : a.IsConn → 1 ≤ α.data.top) (hU : ∀ c, buildingClass δ (α.piece c) ∈ (𝒟 (α.piece c).cls).U) {Λ : FormSpace δ → ℚ≥0} {e : α.Forms} (h : IsProductAt (Λ (formClass α e)) (fun c => (𝒟 (α.piece c).cls).Λ) e)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (he : 0 < Λ (formClass α e)) (hcr : α.cr = s • e) : (buildingClass δ α, s) ∈ prodSols 𝒟 a := by
  classical
  unfold IsProductAt at h
  split_ifs at h with h0
  · refine mem_prodSols.2 ⟨hα, ht, fun x hx => ?_, fun c => ClassData.mem_sols.2 ⟨hU c, hs, α.resForm c e, ?_, ?_⟩⟩
    · have h1 := congrArg (fun e : α.Forms => e.down.1 x) hcr
      exact h1.trans ((congrArg (s • ·) (h0 x hx)).trans (smul_zero _))
    · rw [h] at he
      exact pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.1 he.ne' c (Finset.mem_univ c))
    · rw [← Building.resForm_cr, hcr, Building.resForm_smul]
  · exact absurd (h ▸ he) (lt_irrefl _)

/-- **D1.8**: the solutions of the collar formula near `p` are the products of solutions. -/
theorem collarSolutions_of (hn : 2 ≤ n) (hP : ProductFormulaNear R) (hE : CollarExists R) (hU : CollarUnique R) : CollarSolutions R := by
  classical
  intro hc 𝒟 a h𝒟 p t hp Λ hΛ
  obtain ⟨hpa, -, hcyl, hsol⟩ := mem_prodSols.1 hp
  -- the neighbourhoods at the parts
  obtain ⟨X, Φ, hX, hnear⟩ := piecesNear_of_collar' hn hE hU hc h𝒟 hp hΛ
  have hemp : ∀ P : PartData p, P.y.cls ∉ emptyClasses δ := fun P => cls_notMem_of_pieces fun b' => by
    obtain ⟨f, -, -, hf⟩ := P.piecesOfPart
    obtain ⟨Ψ, -⟩ := hf b'
    rw [show (P.y.piece b').cls = (p.piece (f b')).cls from (cls_eq_of_iso (Ψ)).symm]
    exact (h𝒟.isGood_piece hc hp _).1
  have hpart : ∀ P : PartData p, IsGood R stdRho 𝒟 P.y.cls → buildingClass δ P.y ∈ (𝒟 P.y.cls).U := fun P hP => by
    refine (mem_sols_of_pieces (t := t) hP (P.cylHolomorphic hcyl) fun b' => ?_).1
    obtain ⟨f, -, -, hf⟩ := P.piecesOfPart
    obtain ⟨Ψ, -⟩ := hf b'
    rw [show (P.y.piece b').cls = (p.piece (f b')).cls from (cls_eq_of_iso (Ψ)).symm, buildingClass_eq.2 ⟨Ψ⟩]
    exact hsol _
  obtain ⟨𝒞₀, -⟩ := exists_partCover Φ hcyl (fun _ _ _ => univ) (fun _ _ _ => univ_mem) fun _ _ _ => NearTest.empty _ _ _ _
  let N : ∀ i, Set ((𝒞₀.Xc i).Sp 0) := fun i => {r | ∀ hr : r ∈ (𝒞₀.Xc i).O, buildingClass δ ((𝒞₀.Xc i).glued r hr) ∈ classSet δ (𝒞₀.P i).y.cls ∧ (IsGood R stdRho 𝒟 (𝒞₀.P i).y.cls → buildingClass δ ((𝒞₀.Xc i).glued r hr) ∈ (𝒟 (𝒞₀.P i).y.cls).U)}
  have hN : ∀ i, N i ∈ 𝓝 (𝒞₀.Xc i).center := fun i => by
    obtain ⟨ε, h1, h2⟩ := ChartData.exists_ball_class (𝒞₀.full i) (isClopen_classSet (𝒞₀.P i).y.cls).isOpen (by rw [← buildingClass_eq.2 ⟨𝒞₀.Φc i⟩]; exact mem_classSet_iff.2 rfl)
    by_cases hPg : IsGood R stdRho 𝒟 (𝒞₀.P i).y.cls
    · obtain ⟨ε', h1', h2'⟩ := ChartData.exists_ball_class (𝒞₀.full i) hPg.isOpen_U (by rw [← buildingClass_eq.2 ⟨𝒞₀.Φc i⟩]; exact hpart _ hPg)
      filter_upwards [Metric.ball_mem_nhds _ h1, Metric.ball_mem_nhds _ h1'] with r hr hr' hrO
      exact ⟨h2 r hrO hr, fun _ => h2' r hrO hr'⟩
    · filter_upwards [Metric.ball_mem_nhds _ h1] with r hr hrO
      exact ⟨h2 r hrO hr, fun h => absurd h hPg⟩
  let 𝒞 : PartCover Φ := { 𝒞₀ with U := N, mem_U := hN }
  -- the neighbourhood of `p`
  obtain ⟨V₁, hV₁, hpV₁, h1⟩ := exists_open_member hX Φ (hnear 𝒞)
  obtain ⟨V₂, hV₂, hpV₂, h2⟩ := hP hc 𝒟 a h𝒟 p t hp Λ hΛ
  obtain ⟨V₃, Λ', hV₃, hpV₃, hm, hΛ', -⟩ := hE hc 𝒟 a h𝒟 p t hp
  obtain ⟨V₄, hV₄, hpV₄, h4⟩ := hU hc 𝒟 a h𝒟 p t hp Λ Λ' hΛ hΛ'
  refine ⟨V₁ ∩ V₂ ∩ (V₃ ∩ V₄) ∩ classSet δ a, ((hV₁.inter hV₂).inter (hV₃.inter hV₄)).inter (isClopen_classSet a).isOpen, ⟨⟨⟨hpV₁, hpV₂⟩, hpV₃, hpV₄⟩, mem_classSet_iff.2 hpa⟩, ?_⟩
  rintro α ⟨⟨⟨a1, a2⟩, a3, a4⟩, a5⟩ ht s hs
  have hα : α.cls = a := mem_classSet_iff.1 a5
  constructor
  · rintro ⟨e, he, hcr⟩
    obtain ⟨x, hx, hxO, ⟨f⟩⟩ := h1 α a1
    obtain ⟨i, hi, -⟩ := hx hxO ⟨s, f.actCLE e, by rwa [formClass_iso], by rw [← Building.actCLE_cr f, hcr, map_smul]⟩
    choose r hr Ψ hrU _ using hi
    have b1 : ∀ c, ((X.glued x hxO).piece c).cls = (𝒞.P (i c)).y.cls := fun c => (cls_eq_of_iso (Ψ c)).trans (mem_classSet_iff.1 (hrU c (hr c)).1)
    have b2 : ∀ c : (X.glued x hxO).floorPieces, ((X.glued x hxO).piece c).cls ∉ emptyClasses δ := fun c => b1 c ▸ hemp _
    have hα' : (X.glued x hxO).cls = a := (cls_eq_of_iso f).trans hα
    have ht' : a.IsConn → 1 ≤ (X.glued x hxO).data.top := fun h => f.top ▸ ht h
    have b3 : ∀ c, IsGood R stdRho 𝒟 (𝒞.P (i c)).y.cls := fun c => h𝒟.2 _ (hemp _) (b1 c ▸ piece_lt hc hα' ht' b2 c)
    have b4 : ∀ c, buildingClass δ ((X.glued x hxO).piece c) ∈ (𝒟 ((X.glued x hxO).piece c).cls).U := fun c => by
      rw [b1 c, ← buildingClass_eq.2 ⟨Ψ c⟩]
      exact (hrU c (hr c)).2 (b3 c)
    have b5 := h2 (X.glued x hxO) (by rwa [← buildingClass_eq.2 ⟨f⟩]) ht' b4 (f.actCLE e)
    rw [buildingClass_eq.2 ⟨f⟩]
    exact mem_prodSols_of_product hα' ht' b4 b5 hs (by rwa [formClass_iso]) (by rw [← Building.actCLE_cr f, hcr, map_smul])
  · intro hsα
    obtain ⟨-, -, c1, c2⟩ := mem_prodSols.1 hsα
    choose c3 _ ec c4 c5 using fun c => ClassData.mem_sols.1 (c2 c)
    by_cases h0 : s = 0
    · subst h0
      obtain ⟨x, hx⟩ := surjective_g R (buildingClass δ α)
      obtain ⟨e, he⟩ := ((ebClass R).hasRepNear (hm.2 x (by change R.g x ∈ V₃; rw [hx]; exact a3))).exists_pos
      obtain ⟨β, e', h5⟩ := exists_formClass (R.S.Γ (R.S.A.E.toEpGroupoid.π (e : R.S.A.W)))
      have h6 : buildingClass δ β = buildingClass δ α := by
        rw [← hx, ← formBase_formClass β e', h5, formBase_Γ, show R.S.A.P (e : R.S.A.W) = x from e.2]
      obtain ⟨f⟩ := buildingClass_eq.1 h6
      refine ⟨f.actCLE e', ?_, ?_⟩
      · rw [h4 _ (by rw [formBase_formClass]; exact a4), formClass_iso, h5]; exact he
      · rw [zero_smul]
        exact cr_eq_zero_of_pieces c1 fun c => by rw [c5 c, zero_smul]
    · refine ⟨s⁻¹ • α.cr, ?_, by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
      have h5 := h2 α a2 ht c3 (s⁻¹ • α.cr)
      have h6 : Building.VanishesOnCyl (s⁻¹ • α.cr) := fun x hx => (congrArg (s⁻¹ • ·) (c1 x hx)).trans (smul_zero _)
      rw [IsProductAt, if_pos h6] at h5
      rw [h5]
      refine Finset.prod_pos fun c _ => ?_
      rw [Building.resForm_smul, Building.resForm_cr, c5 c, smul_smul, inv_mul_cancel₀ h0, one_smul]
      exact c4 c

end SFT

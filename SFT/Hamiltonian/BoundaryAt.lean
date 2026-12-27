import SFT.Hamiltonian.Hamiltonian
import SFT.Perturbation.PieceLimitsAssembly

/-!
# The boundary identity for one choice of the decorations

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8 and 2.2; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14–16.

* **`Building.BoundaryIdentityAt hN C dec`**: the boundary identity for the decorations made from one decoration `dec α` of every building: `dec v` on the lower curve, and on the upper curve `dec u` with the markers at the matched ends moved to the markers which fit.
  It is a consequence of `BoundaryIdentity`, where all decorations which fit are allowed.
* **`Building.RigidCount.hamiltonian_mul_self_of_at`**: it is enough for `H H = 0`, and the Hamiltonian may be formed with other decorations.
* **`Building.boundaryIdentityAt_of_sum`**: the boundary identity in terms of the boundary points. If the signed count `F` of the branches at the joined buildings is the product of the signed weights of the two curves with the sign `faceSign`, and the sum of `F` over the
  isomorphism classes of joined buildings of a class, each with the weight `1/#Aut`, is zero, then `BoundaryIdentityAt` holds.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace SFT

/-- A sum over disjoint sets, one after the other. -/
theorem finsum_finsum_mem_of_disjoint {X Z V : Type*} [AddCommMonoid V] (S : X → Set Z) (hd : ∀ x y z, z ∈ S x → z ∈ S y → x = y) (g : Z → V) (hfin : {z | (∃ x, z ∈ S x) ∧ g z ≠ 0}.Finite) : ∑ᶠ x, ∑ᶠ z ∈ S x, g z = ∑ᶠ z ∈ {z | ∃ x, z ∈ S x}, g z := by
  classical
  let I : Set X := {x | ∃ z ∈ S x, g z ≠ 0}
  have hI : I.Finite := by
    refine Finite.of_finite_image (f := fun x => {z | z ∈ S x ∧ g z ≠ 0}) ((hfin.finite_subsets).subset ?_) fun x hx y _ hxy => ?_
    · rintro _ ⟨x, -, rfl⟩
      exact fun z hz => ⟨⟨x, hz.1⟩, hz.2⟩
    · obtain ⟨z, hz⟩ := hx
      exact hd x y z hz.1 ((Set.ext_iff.1 hxy z).1 hz).1
  have h1 : ∀ x, ∑ᶠ z ∈ S x, g z = ∑ᶠ z ∈ S x ∩ support g, g z := fun x => (finsum_mem_inter_support g (S x)).symm
  have h2 : ∑ᶠ x, ∑ᶠ z ∈ S x, g z = ∑ᶠ x ∈ I, ∑ᶠ z ∈ S x ∩ support g, g z := by
    refine finsum_congr fun x => ?_
    by_cases hx : x ∈ I
    · rw [finsum_eq_if, if_pos hx, h1]
    · rw [finsum_eq_if, if_neg hx, h1]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_
      exact absurd ⟨z, hz.1, hz.2⟩ hx
  rw [h2, ← finsum_mem_biUnion (fun x _ y _ hxy => disjoint_left.2 fun z hz hz' => hxy (hd x y z hz.1 hz'.1)) hI fun x _ => hfin.subset fun z hz => ⟨⟨x, hz.1⟩, hz.2⟩,
    ← finsum_mem_inter_support g {z | ∃ x, z ∈ S x}]
  refine finsum_mem_congr (Set.ext fun z => ?_) fun _ _ => rfl
  simp only [mem_iUnion, exists_prop]
  exact ⟨fun ⟨x, _, hz⟩ => ⟨⟨x, hz.1⟩, hz.2⟩, fun ⟨⟨x, hx⟩, hz⟩ => ⟨x, ⟨z, hx, hz⟩, hx, hz⟩⟩

namespace Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}
  [T2Space Q] [CompactSpace Q] {J : H.CompatibleJ} {δ : WeightSequence J} {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- **The boundary identity for the decorations made from `dec`.** As `BoundaryIdentity`, with the decoration `dec v` of the lower curve and `fitTo (dec v) (dec u) M` of the upper curve, for all pairs `v`, `u` and all matchings `M`. -/
def BoundaryIdentityAt (hN : H.IsNondegenerate) (C : RigidCount δ par bp) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : Prop :=
  ∀ a : BClass H, a.IsConn → AllGood a.1.2.2.1 → AllGood a.1.2.2.2 →
    ∑ᶠ x : ClOne δ × ClOne δ, ∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | M.dom.Nonempty ∧ (joinOut x M).cls = a},
      (wt x.1.1.out * wt x.2.1.out * (-1) * faceSign M (dec _) (RigidCount.fitTo (dec _) (dec _) M) par * C.σ _ (RigidCount.fitTo (dec _) (dec _) M) * C.σ _ (dec x.1.1.out)) •
        joinWord M (dec _) (RigidCount.fitTo (dec _) (dec _) M) (vars hN par) = 0

variable {C : RigidCount δ par bp} {hN : H.IsNondegenerate}

theorem BoundaryIdentity.at (h : BoundaryIdentity hN C) (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : BoundaryIdentityAt hN C dec := fun a h1 h2 h3 =>
  h a h1 h2 h3 (fun x _ => dec x.1.1.out) (fun _ M => RigidCount.fitTo (dec _) (dec _) M) fun _ M => RigidCount.fits_fitTo _ _ M

namespace RigidCount

/-- The boundary identity for the words, for one choice of the decorations. -/
theorem boundary_pieces_of_at {dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α} (h : BoundaryIdentityAt hN C dec) : (C.pieces hN dec).Boundary := fun m => by
  have h := h (clsOf m) (Multiset.card_singleton _) (fun o ho => by obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 ho; exact ⟨g, rfl⟩) (fun o ho => by obtain ⟨g, -, rfl⟩ := Multiset.mem_map.1 ho; exact ⟨g, rfl⟩)
  exact (finsum_congr fun x => (C.sum_pair hN dec x m).symm).trans h

/-- **`H H = 0` from the boundary identity for one choice of the decorations.** The Hamiltonian does not depend on the choice, so it may be formed with other decorations. -/
theorem hamiltonian_mul_self_of_at {dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α} (h : BoundaryIdentityAt hN C dec) (dec' : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) : C.hamiltonian hN dec' * C.hamiltonian hN dec' = 0 := by
  rw [C.hamiltonian_indep hN dec dec']
  exact (C.pieces hN dec).H_mul_H (boundary_pieces_of_at h)

/-- **`D = [H, ·]` is a differential.** -/
theorem D_D_of_at {dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α} (h : BoundaryIdentityAt hN C dec) (dec' : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (f : Weyl.W (vars hN par)) :
    Weyl.W.D (C.hamiltonian hN dec') (Weyl.W.D (C.hamiltonian hN dec') f) = 0 := by
  rw [C.hamiltonian_indep hN dec dec']
  exact (C.pieces hN dec).D_D (boundary_pieces_of_at h) f

end RigidCount

/-! ## 2. The boundary points -/

/-- The two curves of a joined building are determined up to isomorphism. -/
theorem IsJoin.nonempty_iso {k : ℕ} {o : OrbitsStar H → ℝ} {hk : 3 ≤ k} {ho : ∀ p, 0 < o p} {v u v' u' α : Building H k o} (h : IsJoin hk ho v u α) (h' : IsJoin hk ho v' u' α) : Nonempty (Iso v v') ∧ Nonempty (Iso u u') := by
  obtain ⟨-, -, p, q, hp, hq, -, ⟨f⟩, ⟨g⟩⟩ := h
  obtain ⟨-, -, p', q', hp', hq', hall, ⟨f'⟩, ⟨g'⟩⟩ := h'
  have h1 : p = p' := (hall p).resolve_right fun e => by rw [e, hq'] at hp; exact one_ne_zero hp
  have h2 : q = q' := (hall q).resolve_left fun e => by rw [e, hp'] at hq; exact one_ne_zero hq.symm
  subst h1 h2
  exact ⟨⟨f.symm.trans f'⟩, ⟨g.symm.trans g'⟩⟩

/-- Isomorphic buildings have the same number of floors. -/
theorem Iso.top_le {α β : Building H 3 (δ.δ 0).δ} (f : Iso α β) : α.data.top ≤ β.data.top := by
  obtain ⟨x, hx, -⟩ := α.isBuilding.nontrivial α.data.top le_rfl
  rw [← hx, ← f.floor x]
  exact β.isBuilding.floor_le _

/-- A building isomorphic to a joined building is one. -/
theorem IsJoin.iso {v u α β : Building H 3 (δ.δ 0).δ} (h : IsJoin le_rfl (δ.δ 0).pos v u α) (f : Iso α β) : IsJoin le_rfl (δ.δ 0).pos v u β := by
  obtain ⟨ht, hs, p, q, hp, hq, hall, ⟨a⟩, ⟨b⟩⟩ := h
  obtain ⟨κ, hκ, hg⟩ := exists_piecesEquiv f
  have hfl : ∀ c, pieceFloor (κ c) = pieceFloor c := fun c => by
    obtain ⟨g, hg⟩ := hg c
    obtain ⟨y, hy⟩ : ∃ y, α.pieceIncl c y = pieceBase c := (α.dom.range_incl _).superset (show pieceBase c ∈ pieceSet c from rfl)
    have h1 : f.φ.φ (pieceBase c) ∈ pieceSet (κ c) := by rw [← hy, ← hg y]; exact (β.dom.range_incl _).subset ⟨_, rfl⟩
    rw [← floor_of_mem_pieceSet h1, f.floor]; rfl
  refine ⟨le_antisymm (ht ▸ f.symm.top_le) (ht ▸ f.top_le), hs.iso le_rfl (δ.δ 0).pos (δ.δ 0).lt f, κ p, κ q, (hfl p).trans hp, (hfl q).trans hq, fun r => ?_, ⟨(hg p).choose.symm.trans a⟩, ⟨(hg q).choose.symm.trans b⟩⟩
  obtain ⟨c, rfl⟩ := hκ.surjective r
  exact (hall c).imp (congrArg κ) (congrArg κ)

variable (δ) in
/-- **The boundary points of the class `a`**: the isomorphism classes of the buildings of the class `a` with two floors which are joined from two connected curves `v`, `u` of height one and trivial cylinders. -/
def joinClasses (a : BClass H) : Set (Cl H 3 (δ.δ 0).δ) := {z | z.out.cls = a ∧ ∃ x : ClOne δ × ClOne δ, x.1.1.out.cls.IsConn ∧ x.2.1.out.cls.IsConn ∧ IsJoin le_rfl (δ.δ 0).pos x.1.1.out x.2.1.out z.out}

/-- **The boundary identity in terms of the boundary points.** Let `F` be a function of the buildings which depends only on the isomorphism class. Suppose:
* (product rule) at the joined building of two curves `v` (below), `u` (above) along a matching `M ≠ ∅` it is `- faceSign · σ(u) σ(v)` times the word of the free ends, for the decorations made from `dec`;
* (Stokes) for every connected class `a` with good free ends, `F` is not zero at finitely many boundary points of the class `a` only, and the sum of `F`, with the weights `1/#Aut`, over the boundary points is zero.

Then the boundary identity holds for `dec`. In the application `F` is the sum over the branches of the perturbation through the boundary point of their weights, with the sign of the boundary orientation, times the word of the free ends. -/
theorem boundaryIdentityAt_of_sum (dec : ∀ α : Building H 3 (δ.δ 0).δ, Deco bp α) (F : Building H 3 (δ.δ 0).δ → Weyl.W (vars hN par)) (hF : ∀ α β, Nonempty (Iso α β) → F α = F β)
    (hprod : ∀ x : ClOne δ × ClOne δ, x.1.1.out.cls.IsConn → x.2.1.out.cls.IsConn → ∀ M : PMatching x.1.1.out x.2.1.out, M.dom.Nonempty → AllGood (joinOut x M).cls.1.2.2.1 → AllGood (joinOut x M).cls.1.2.2.2 →
      F (joinOut x M) = (-1 * faceSign M (dec _) (RigidCount.fitTo (dec _) (dec _) M) par * C.σ _ (RigidCount.fitTo (dec _) (dec _) M) * C.σ _ (dec x.1.1.out)) • joinWord M (dec _) (RigidCount.fitTo (dec _) (dec _) M) (vars hN par))
    (hfin : ∀ a : BClass H, a.IsConn → AllGood a.1.2.2.1 → AllGood a.1.2.2.2 → {z | z ∈ joinClasses δ a ∧ F z.out ≠ 0}.Finite)
    (hsum : ∀ a : BClass H, a.IsConn → AllGood a.1.2.2.1 → AllGood a.1.2.2.2 → ∑ᶠ z ∈ joinClasses δ a, wt z.out • F z.out = 0) : BoundaryIdentityAt hN C dec := by
  classical
  intro a ha h1 h2
  have hcl : ∀ {α β : Building H 3 (δ.δ 0).δ}, Iso α β → β.cls = α.cls := fun f => cls_iso f le_rfl (δ.δ 0).pos (δ.δ 0).lt
  let F' : Building H 3 (δ.δ 0).δ → Weyl.W (vars hN par) := fun α => if α.cls = a then F α else 0
  have hF' : ∀ α β, Nonempty (Iso α β) → F' α = F' β := fun α β ⟨f⟩ => by simp only [F', hcl f, hF α β ⟨f⟩]
  let S : ClOne δ × ClOne δ → Set (Cl H 3 (δ.δ 0).δ) := fun x => {z | x.1.1.out.cls.IsConn ∧ x.2.1.out.cls.IsConn ∧ z.out.cls = a ∧ IsJoin le_rfl (δ.δ 0).pos x.1.1.out x.2.1.out z.out}
  have hS : joinClasses δ a = {z | ∃ x, z ∈ S x} := Set.ext fun z => ⟨fun ⟨h3, x, h4, h5, h6⟩ => ⟨x, h4, h5, h3, h6⟩, fun ⟨x, h4, h5, h3, h6⟩ => ⟨h3, x, h4, h5, h6⟩⟩
  have hd : ∀ x y z, z ∈ S x → z ∈ S y → x = y := fun x y z hx hy => by
    obtain ⟨h3, h4⟩ := hx.2.2.2.nonempty_iso hy.2.2.2
    have h5 := toCl_eq_iff.2 h3
    have h6 := toCl_eq_iff.2 h4
    rw [toCl_out, toCl_out] at h5 h6
    exact Prod.ext (Subtype.ext h5) (Subtype.ext h6)
  -- the terms of one pair of curves
  have key : ∀ x : ClOne δ × ClOne δ, (∑ᶠ M ∈ {M : PMatching x.1.1.out x.2.1.out | M.dom.Nonempty ∧ (joinOut x M).cls = a},
      (wt x.1.1.out * wt x.2.1.out * (-1) * faceSign M (dec _) (RigidCount.fitTo (dec _) (dec _) M) par * C.σ _ (RigidCount.fitTo (dec _) (dec _) M) * C.σ _ (dec x.1.1.out)) •
        joinWord M (dec _) (RigidCount.fitTo (dec _) (dec _) M) (vars hN par)) = ∑ᶠ z ∈ S x, wt z.out • F z.out := fun x => by
    by_cases hc : x.1.1.out.cls.IsConn ∧ x.2.1.out.cls.IsConn
    swap
    · rw [show S x = ∅ from eq_empty_of_forall_notMem fun z hz => hc ⟨hz.1, hz.2.1⟩, finsum_mem_empty]
      refine finsum_mem_eq_zero_of_forall_eq_zero fun M _ => ?_
      rcases not_and_or.1 hc with h3 | h3
      · rw [by_contra fun h4 => h3 (C.rigid _ (dec x.1.1.out) h4).2.2.1, mul_zero, zero_smul]
      · rw [by_contra fun h4 => h3 (C.rigid _ (RigidCount.fitTo (dec _) (dec _) M) h4).2.2.1, mul_zero, zero_mul, zero_smul]
    have h3 := sum_isJoin (hk := le_rfl) (hδ := (δ.δ 0).pos) (hδ' := (δ.δ 0).lt) x.1.2 x.2.2 hc.1 hc.2 F' hF'
    have h4 : ∑ᶠ z ∈ {z : Cl H 3 (δ.δ 0).δ | ∃ α, α.toCl = z ∧ IsJoin le_rfl (δ.δ 0).pos x.1.1.out x.2.1.out α ∧ α.cls.IsConn}, wt z.out • F' z.out = ∑ᶠ z ∈ S x, wt z.out • F z.out := by
      refine finsum_congr fun z => ?_
      by_cases hz : z ∈ S x
      · have h5 : z ∈ {z : Cl H 3 (δ.δ 0).δ | ∃ α, α.toCl = z ∧ IsJoin le_rfl (δ.δ 0).pos x.1.1.out x.2.1.out α ∧ α.cls.IsConn} := ⟨z.out, toCl_out z, hz.2.2.2, hz.2.2.1 ▸ ha⟩
        rw [finsum_eq_if, if_pos h5, finsum_eq_if, if_pos hz]
        simp only [F', if_pos hz.2.2.1]
      · rw [finsum_eq_if, finsum_eq_if, if_neg hz]
        split_ifs with h5
        · obtain ⟨α, rfl, h6, -⟩ := h5
          obtain ⟨f⟩ := toCl_eq_iff.1 (toCl_out α.toCl).symm
          have h7 : α.toCl.out.cls ≠ a := fun h7 => hz ⟨hc.1, hc.2, h7, h6.iso f⟩
          simp only [F', if_neg h7, smul_zero]
        · rfl
    have := PMatching.finite le_rfl (δ.δ 0).pos (δ.δ 0).lt x.1.1.out x.2.1.out
    rw [← h4, h3, smul_finsum_mem (Set.toFinite _)]
    refine finsum_congr fun M => ?_
    rw [finsum_eq_if, finsum_eq_if]
    by_cases hM : M.dom.Nonempty
    swap
    · rw [if_neg fun h5 => hM h5.1, if_neg (show M ∉ {M : PMatching x.1.1.out x.2.1.out | M.dom.Nonempty} from hM)]
    rw [if_pos (show M ∈ {M : PMatching x.1.1.out x.2.1.out | M.dom.Nonempty} from hM)]
    by_cases hM' : (joinOut x M).cls = a
    · rw [if_pos (show M ∈ {M : PMatching x.1.1.out x.2.1.out | M.dom.Nonempty ∧ (joinOut x M).cls = a} from ⟨hM, hM'⟩)]
      have h5 : F' (joinOut x M) = F (joinOut x M) := if_pos hM'
      refine Eq.trans ?_ (congrArg _ (h5.trans (hprod x hc.1 hc.2 M hM (hM' ▸ h1) (hM' ▸ h2)))).symm
      rw [smul_smul]
      congr 1
      ring
    · rw [if_neg fun h5 => hM' h5.2]
      have h5 : F' (joinOut x M) = 0 := if_neg hM'
      exact ((congrArg _ h5).trans (smul_zero _)).symm
  rw [finsum_congr key, finsum_finsum_mem_of_disjoint S hd _ ?_, ← hS]
  · exact hsum a ha h1 h2
  · refine (hfin a ha h1 h2).subset fun z hz => ⟨hS ▸ hz.1, fun h3 => hz.2 ?_⟩
    simp only [h3, smul_zero]

end Building

end SFT

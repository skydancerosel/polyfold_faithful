import SFT.Filler.SectionBundle

/-!
# The change of the fibre of a strong bundle retraction

HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definitions 2.6.1, 2.6.4 and 8.10.

Let `R(u, ξ) = (r(u), Γ(u) ξ)` be a strong bundle retraction with fibres in `F`, and let `A(u) : F → F'`, `B(u) : F' → F` be sc-smooth families with `B(u) A(u) ξ = ξ` on the fibres `ker(1 - Γ(u))`. Then
`(u, η) ↦ (r(u), A(ru) Γ(u) B(ru) η)` is a strong bundle retraction with fibres in `F'`, and `(u, ξ) ↦ (u, A(u) ξ)` is a strong bundle isomorphism.

* `RetractBundle.ofFibMap`: a strong bundle retraction from a family of projections; `RetractBundle.gam`: the family `Γ`.
* **`RetractBundle.conj`**: the new retraction; `mem_conj_fib`: its fibre is `A(u)` of the fibre.
* **`RetractBundle.conj_isFibIso`**: the isomorphism; **`RetractBundle.conj_isSmoothSec`**: sc-smooth sections go to sc-smooth sections.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir

noncomputable section

namespace SFT.RetractBundle

variable {E F F' : ScBanach} {C O : Set (E 0)}

/-! ## 1. Retractions from families of projections -/

/-- **A strong bundle retraction** `(u, h) ↦ (r(u), Γ(u) h)` from a family of projections `Γ(u) = Γ(r(u))`. -/
def ofFibMap (r : ScRetraction E C) (hO : r.retract = O) (Γ : E 0 → F 0 →L[ℝ] F 0) (hΓ : ScFibMap r.U Γ) (hr : ∀ u ∈ r.U, Γ (r u) = Γ u) (hid : ∀ u ∈ r.U, ∀ h, Γ u (Γ u h) = Γ u h) :
    RetractBundle E F C O where
  U := r.U
  R p := (r p.1, Γ p.1 p.2)
  relOpen := r.relOpen
  isRetraction := by
    obtain ⟨Γ₁, h1, h2⟩ := hΓ.one
    have d0 := (r.relOpen.prod_univ F).isScDomain
    have d1 := (r.relOpen.prod_univ F.shift).isScDomain
    have f0 : IsScSmooth (E := E.prod F) (F := E) (r.U ×ˢ univ) (r ∘ Prod.fst) := IsScSmooth.comp d0 r.isScDomain r.isScSmooth ((E.prodFstOp F).isScSmooth d0) fun p hp => hp.1
    have f1 : IsScSmooth (E := E.prod F.shift) (F := E) (r.U ×ˢ univ) (r ∘ Prod.fst) := IsScSmooth.comp d1 r.isScDomain r.isScSmooth ((E.prodFstOp F.shift).isScSmooth d1) fun p hp => hp.1
    refine { mapsTo := fun p hp => ⟨r.mapsTo hp.1, mem_univ _⟩, fst_independent := fun _ _ _ _ => rfl, fiber_linear := fun u _ => (Γ u).toLinearMap.isLinear, preserves_filtration := ?_, isScSmooth_zero := f0.scPair d0 hΓ.zero, isScSmooth_one := ?_, idem := fun p hp => ?_ }
    · rintro m k hk _ hu ⟨u, rfl⟩ _ ⟨h, rfl⟩
      refine ⟨r.isScSmooth.isSc1.isSc0.mem_range m u hu, ?_⟩
      rcases Nat.lt_or_ge k (m + 1) with hkm | hkm
      · obtain ⟨u', hu'⟩ : E.toBase m u ∈ range (E.toBase k) := antitone_nat_of_succ_le (f := fun m => range (E.toBase m)) E.range_toBase_succ_le (by omega : k ≤ m) ⟨u, rfl⟩
        have h3 := hΓ.zero.isSc1.isSc0.mem_range k ((u', h) : (E.prod F) k) (by rw [ScBanach.lvlSet, mem_preimage, ScBanach.prod_toBase]; exact ⟨(congrArg (· ∈ r.U) hu').mpr hu, mem_univ _⟩)
        rw [ScBanach.prod_toBase] at h3
        change Γ (E.toBase k u') (F.toBase k h) ∈ _ at h3
        rwa [hu'] at h3
      · obtain rfl : k = m + 1 := by omega
        obtain ⟨y, hy⟩ := h1.isSc1.isSc0.mem_range m ((u, h) : (E.prod F.shift) m) (by rw [ScBanach.lvlSet, mem_preimage, ScBanach.prod_toBase]; exact ⟨hu, mem_univ _⟩)
        rw [ScBanach.prod_toBase] at hy
        have h3 := h2 (E.toBase m u) hu (F.shift.toBase m h)
        have h4 := (congrArg (F.toBase 1) hy).trans h3
        rw [← F.shift_toBase, ← F.shift_toBase] at h4
        exact ⟨y, h4⟩
    · refine (f1.scPair d1 h1).congr d1 fun p hp => ?_
      refine Prod.ext rfl (F.toBase_injective 1 ?_)
      exact (h2 p.1 hp.1 p.2).trans (Function.invFun_eq (f := F.toBase 1) (b := Γ p.1 (F.toBase 1 p.2)) ⟨_, h2 p.1 hp.1 p.2⟩).symm
    · refine Prod.ext (r.idem _ hp.1) ?_
      change Γ (r p.1) (Γ p.1 p.2) = Γ p.1 p.2
      rw [hr _ hp.1, hid _ hp.1]
  retract_eq := by
    rw [← hO]
    ext u
    rw [ScRetraction.mem_retract_iff, ScRetraction.mem_retract_iff]
    rfl

variable (D : RetractBundle E F C O)

open scoped Classical in
/-- **The family `Γ`** of a strong bundle retraction. -/
def gam (u : E 0) : F 0 →L[ℝ] F 0 :=
  if hu : u ∈ D.U then
    ⟨(D.isRetraction.fiber_linear u hu).mk' _, continuous_snd.comp ((D.isRetraction.isScSmooth_zero.isSc1.isSc0.continuousOn_base).comp_continuous (continuous_const.prodMk continuous_id) fun _ => ⟨hu, mem_univ _⟩)⟩
  else 0

theorem gam_apply {u : E 0} (hu : u ∈ D.U) (ξ : F 0) : D.gam u ξ = (D.R (u, ξ)).2 := by simp only [gam, dif_pos hu]; rfl

theorem scFibMap_gam : ScFibMap D.U D.gam where
  zero := by
    have d0 := (D.relOpen.prod_univ F).isScDomain
    have h1 : IsScSmooth (E := E.prod F) (F := F) (D.U ×ˢ univ) (Prod.snd ∘ D.R) :=
      IsScSmooth.comp d0 (isScDomain_univ _) ((E.prodSndOp F).isScSmooth (isScDomain_univ _)) D.isRetraction.isScSmooth_zero (mapsTo_univ _ _)
    exact h1.congr d0 fun p hp => (D.gam_apply hp.1 p.2).symm
  one := by
    have d1 := (D.relOpen.prod_univ F.shift).isScDomain
    refine ⟨Prod.snd ∘ shiftFiber D.R, IsScSmooth.comp d1 (isScDomain_univ _) ((E.prodSndOp F.shift).isScSmooth (isScDomain_univ _)) D.isRetraction.isScSmooth_one (mapsTo_univ _ _), fun u hu ξ => ?_⟩
    exact (D.isRetraction.toBase_shiftFiber_snd (p := (u, ξ)) hu).trans (D.gam_apply hu _).symm

theorem base_mem {u : E 0} (hu : u ∈ D.U) : D.base u ∈ O := by
  have h := D.base.apply_mem_retract hu
  rw [base, D.retract_eq] at h
  exact h

theorem gam_mem {u : E 0} (hu : u ∈ D.U) (ξ : F 0) : D.gam (D.base u) ξ ∈ D.fib ⟨D.base u, D.base_mem hu⟩ := by
  have h1 := D.base.mapsTo hu
  rw [mem_fib]
  exact (congrArg (fun v => (D.R (D.base u, v)).2) (D.gam_apply h1 ξ)).trans ((D.isRetraction.fiber_idem D.relOpen (D.base.apply_mem_retract hu) ξ).trans (D.gam_apply h1 ξ).symm)

theorem gam_fib {u : O} {ξ : F 0} (h : ξ ∈ D.fib u) : D.gam u.1 ξ = ξ := (D.gam_apply (D.mem_U u.2) ξ).trans (D.mem_fib.1 h)

lemma base_eq {u : E 0} (hu : u ∈ O) : D.base u = u := D.base.apply_eq_self_of_mem_retract (by rw [base, D.retract_eq]; exact hu)

/-! ## 2. The change of the fibre -/

section Conj

variable {A : E 0 → F 0 →L[ℝ] F' 0} {B : E 0 → F' 0 →L[ℝ] F 0} (hA : ScFibMap D.U fun u => A (D.base u)) (hB : ScFibMap D.U fun u => B (D.base u))
  (hBA : ∀ (u : O), ∀ ξ ∈ D.fib u, B u.1 (A u.1 ξ) = ξ)

lemma scFibMap_gam_base : ScFibMap D.U fun u => D.gam (D.base u) := by
  have h1 := ScFibMap.comp D.relOpen D.relOpen D.base.isScSmooth D.base.mapsTo D.scFibMap_gam (ScFibMap.const D.relOpen (ScOperator.id F))
  exact h1.congr D.relOpen fun _ _ => ContinuousLinearMap.ext fun _ => rfl

include hA hB in
lemma scFibMap_conj : ScFibMap D.U fun u => (A (D.base u)).comp ((D.gam (D.base u)).comp (B (D.base u))) :=
  ScFibMap.comp D.relOpen D.relOpen (isScSmooth_id D.relOpen.isScDomain) (mapsTo_id _) hA (ScFibMap.comp D.relOpen D.relOpen (isScSmooth_id D.relOpen.isScDomain) (mapsTo_id _) D.scFibMap_gam_base hB)

/-- **The strong bundle retraction `(u, η) ↦ (r(u), A(ru) Γ(ru) B(ru) η)`** with fibres in `F'`. -/
def conj : RetractBundle E F' C O :=
  ofFibMap D.base D.retract_eq (fun u => (A (D.base u)).comp ((D.gam (D.base u)).comp (B (D.base u)))) (D.scFibMap_conj hA hB) (fun u hu => by simp only [D.base.idem u hu]) fun u hu η => by
    have h1 := D.gam_mem hu (B (D.base u) η)
    change A (D.base u) (D.gam (D.base u) (B (D.base u) (A (D.base u) (D.gam (D.base u) (B (D.base u) η))))) = _
    have h2 := hBA ⟨D.base u, D.base_mem hu⟩ _ h1
    have h3 := D.gam_fib h1
    exact congrArg (A (D.base u)) ((congrArg (D.gam (D.base u)) h2).trans h3)

theorem conj_U : (D.conj hA hB hBA).U = D.U := rfl

theorem conj_R {u : E 0} (hu : u ∈ O) (η : F' 0) : (D.conj hA hB hBA).R (u, η) = (u, A u (D.gam u (B u η))) := by
  change (D.base u, A (D.base u) (D.gam (D.base u) (B (D.base u) η))) = _
  rw [D.base_eq hu]

/-- `A(u)` maps the fibre to the new fibre. -/
theorem conj_mem {u : O} {ξ : F 0} (h : ξ ∈ D.fib u) : A u.1 ξ ∈ (D.conj hA hB hBA).fib u := by
  rw [mem_fib, D.conj_R hA hB hBA u.2]
  change A u.1 (D.gam u.1 (B u.1 (A u.1 ξ))) = _
  rw [hBA u ξ h, D.gam_fib h]

theorem conj_mem_inv {u : O} {η : F' 0} (h : η ∈ (D.conj hA hB hBA).fib u) : B u.1 η ∈ D.fib u ∧ A u.1 (B u.1 η) = η := by
  rw [mem_fib, D.conj_R hA hB hBA u.2] at h
  change A u.1 (D.gam u.1 (B u.1 η)) = η at h
  have h1 : D.gam u.1 (B u.1 η) ∈ D.fib u := by
    have h2 := D.gam_mem (D.mem_U u.2) (B u.1 η)
    rw [mem_fib] at h2 ⊢
    simpa only [D.base_eq u.2] using h2
  have h3 : B u.1 η = D.gam u.1 (B u.1 η) := by rw [← hBA u _ h1, h]
  exact ⟨h3 ▸ h1, by conv_lhs => rw [h3]
                     exact h⟩

/-- **The new fibre is `A(u)` of the fibre**, and `B(u)` is the inverse. -/
theorem mem_conj_fib {u : O} {η : F' 0} : η ∈ (D.conj hA hB hBA).fib u ↔ B u.1 η ∈ D.fib u ∧ A u.1 (B u.1 η) = η :=
  ⟨D.conj_mem_inv hA hB hBA, fun h => h.2 ▸ D.conj_mem hA hB hBA h.1⟩

/-- **Strong bundle isomorphisms over the identity**, given on the fibres by the family `A`, with the inverse `B`. -/
def IsFibIso (D : RetractBundle E F C O) (D' : RetractBundle E F' C O) (A : E 0 → F 0 →L[ℝ] F' 0) (B : E 0 → F' 0 →L[ℝ] F 0) : Prop :=
  ∀ o : O, ∃ (M : D.Total → D'.Total), (∀ k, (M k).down.1 = (k.down.1.1, A k.down.1.1 k.down.1.2)) ∧
    (∀ u : O, ∀ ξ ∈ D.fib u, A u.1 ξ ∈ D'.fib u ∧ B u.1 (A u.1 ξ) = ξ) ∧ (∀ u : O, ∀ η ∈ D'.fib u, B u.1 η ∈ D.fib u ∧ A u.1 (B u.1 η) = η) ∧
    MBLocIso (D.bundle o) (D'.bundle o) id M univ univ

theorem conj_isFibIso : D.IsFibIso (D.conj hA hB hBA) A B := fun o => by
  let M : D.Total → (D.conj hA hB hBA).Total := fun k => ULift.up ⟨(k.down.1.1, A k.down.1.1 k.down.1.2), ((D.conj hA hB hBA).mem_K_iff_fib k.down.2.1).2 (D.conj_mem hA hB hBA ((D.mem_K_iff_fib k.down.2.1).1 k.down.2))⟩
  let M' : (D.conj hA hB hBA).Total → D.Total := fun k => ULift.up ⟨(k.down.1.1, B k.down.1.1 k.down.1.2), (D.mem_K_iff_fib k.down.2.1).2 (D.conj_mem_inv hA hB hBA (((D.conj hA hB hBA).mem_K_iff_fib k.down.2.1).1 k.down.2)).1⟩
  refine ⟨M, fun _ => rfl, fun u ξ h => ⟨D.conj_mem hA hB hBA h, hBA u ξ h⟩, fun u η h => D.conj_mem_inv hA hB hBA h, ?_⟩
  have hid : IsScSmooth (E := E) (F := E) D.U id := isScSmooth_id D.relOpen.isScDomain
  have hd : (saUPolyR D.isScRetract o).IsScDiffeoOn (saUPolyR (D.conj hA hB hBA).isScRetract o) id id univ univ :=
    { isScSmoothOn := isScSmoothOn_of_ambient _ _ o o D.relOpen hid isOpen_univ (fun x _ => D.mem_U x.down.2) fun _ _ => rfl
      isScSmoothOn_inv := isScSmoothOn_of_ambient _ _ o o D.relOpen hid isOpen_univ (fun x _ => D.mem_U x.down.2) fun _ _ => rfl
      mapsTo := mapsTo_univ _ _
      mapsTo_inv := mapsTo_univ _ _
      left_inv := fun _ _ => rfl
      right_inv := fun _ _ => rfl }
  have hv : ∀ u : O, D.base u.1 = u.1 := fun u => D.base_eq u.2
  refine mbLocIso (A := fun u => A (D.base u)) (B := fun u => B (D.base u)) o o hd D.relOpen (fun x _ => D.mem_U x.down.2) hA (fun k _ => ?_) D.relOpen (fun x _ => D.mem_U x.down.2) hB (M' := M') (fun k _ => ?_)
    (fun x _ ξ h => ?_) fun x _ η h => ?_
  · exact Prod.ext rfl (by change A k.down.1.1 _ = A (D.base k.down.1.1) _; rw [hv ⟨_, k.down.2.1⟩])
  · exact Prod.ext rfl (by change B k.down.1.1 _ = B (D.base k.down.1.1) _; rw [hv ⟨_, k.down.2.1⟩])
  · change B (D.base x.down.1) (A (D.base x.down.1) ξ) = ξ
    rw [hv x.down]; exact hBA _ ξ h
  · change A (D.base x.down.1) (B (D.base x.down.1) η) = η
    rw [hv x.down]; exact (D.conj_mem_inv hA hB hBA h).2

/-- **Sections**: if `u ↦ (u, s(u))` is an sc-smooth section, then so is `u ↦ (u, A(u) s(u))`. -/
theorem conj_isSmoothSec {s : E 0 → F 0} (hs : ∀ u ∈ O, D.R (u, s u) = (u, s u)) (hs' : IsScSmooth D.U fun u => s (D.base u)) : (D.conj hA hB hBA).IsSmoothSec fun u => A u (s u) := by
  have h1 : ∀ u ∈ O, (D.conj hA hB hBA).R (u, A u (s u)) = (u, A u (s u)) := fun u hu =>
    ((D.conj hA hB hBA).mem_K_iff.1 (((D.conj hA hB hBA).mem_K_iff_fib hu).2 (D.conj_mem hA hB hBA (u := ⟨u, hu⟩) ((D.mem_K_iff_fib hu).1 (D.mem_K_iff.2 ⟨hu, hs u hu⟩))))).2
  refine ⟨h1, fun o => (D.conj hA hB hBA).isScSmoothSection_sec o h1 ?_⟩
  exact IsScSmooth.comp D.relOpen.isScDomain (D.relOpen.prod_univ F).isScDomain hA.zero ((isScSmooth_id D.relOpen.isScDomain).scPair D.relOpen.isScDomain hs') fun u hu => ⟨hu, mem_univ _⟩

end Conj

end SFT.RetractBundle

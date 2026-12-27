import SFT.Orientation.FlatMap

/-!
# The orientation of an operator on a surface with punctures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the operators of the ends, with the orientations which have been chosen, are glued to the operator on the surface; the orientation of the result is compared with the complex
one); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`D = ∂̄ + A` is a Cauchy–Riemann operator on a surface, with frames at the punctures `x ∈ Γ` and orientations `u_x` of the operators `C_{S_x}` of the ends.

* `mapE`: a linear isomorphism `V ≃ V'` on the functions on the cylinder; `near_mapE`, `glue_mapE_zeroOr`.
* `surfStart`: the orientations from which one starts: the complex one of the operator with the loops `0`, the complex ones of `C_0`, and the `u_x`.
* **`IsSurfOr`**: `r` is the orientation of `D` for the order `l` of the punctures. **`exists_unique_surfOr`**: it exists and is unique.
* **`IsSurfOr.perm`**: the change of the order of the punctures; `IsSurfOr.change`: other orientations at the ends.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

/-! ## 1. Linear isomorphisms on the cylinder -/

section Cyl

variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {k : ℕ} {d d' : ℝ}

/-- **`u ↦ γ u`** on the functions on the cylinder. The weights `d`, `d'` are equal, but they need not be so by definition. -/
def mapE (hk : 2 ≤ k) (γ : V ≃L[ℝ] V') (e : d = d') (hd : 0 ≤ d) (hd' : 0 ≤ d') : Mdl.Sp V k hd ≃L[ℝ] Mdl.Sp V' k hd' := by
  subst e
  exact .equivOfInverse (mapL k hd (γ : V →L[ℝ] V')) (mapL k hd (γ.symm : V' →L[ℝ] V)) (fun u => Mdl.val_injective hk fun p => by rw [val_mapL, val_mapL]; exact γ.symm_apply_apply _)
    fun u => Mdl.val_injective hk fun p => by rw [val_mapL, val_mapL]; exact γ.apply_symm_apply _

variable {hd : 0 ≤ d} {hd' : 0 ≤ d'}

lemma val_mapE (hk : 2 ≤ k) (γ : V ≃L[ℝ] V') (e : d = d') (u : Mdl.Sp V k hd) (p : ℝ × ℝ) : Mdl.val hk (mapE hk γ e hd hd' u) p = γ (Mdl.val hk u p) := by
  subst e; exact val_mapL hk _ u p

lemma pval_mapE (hk : 2 ≤ k) (γ : V ≃L[ℝ] V') (e : d = d') (u : Mdl.Sp V k hd) (z : ℂ) : Mdl.pval hk (mapE hk γ e hd hd' u) z = γ (Mdl.pval hk u z) := by
  by_cases hz : z = 0
  · rw [hz, Mdl.pval_zero, Mdl.pval_zero, map_zero]
  · obtain ⟨p, rfl, -⟩ := exists_expPolar_eq hz
    rw [Mdl.pval_expPolar, Mdl.pval_expPolar, val_mapE]

variable {J : ComplexStr V} {J' : ComplexStr V'} {S : SmLoop V} {S' : SmLoop V'} {γ : V ≃L[ℝ] V'}

theorem capF_mapE (hk : 2 ≤ k) (e : d = d') (hJ : ∀ v, γ (J.J v) = J'.J (γ v)) (hS : ∀ t v, γ (S.1 t v) = S'.1 t (γ v)) (a : CapGap J S d) (a' : CapGap J' S' d') (u) :
    (capF a' k).1 (mapE (show 2 ≤ k + 1 by omega) γ e a.pos.le a'.pos.le u) = mapE hk γ e a.pos.le a'.pos.le ((capF a k).1 u) := by
  subst e; exact capOp_mapL hk (L := (γ : V →L[ℝ] V')) hJ hS u

theorem near_mapE (hk : 2 ≤ k) (e : d = d') (hJ : ∀ v, γ (J.J v) = J'.J (γ v)) (hS : ∀ t v, γ (S.1 t v) = S'.1 t (γ v)) (a : CapGap J S d) (a' : CapGap J' S' d') :
    Near (mapE (show 2 ≤ k + 1 by omega) γ e a.pos.le a'.pos.le) (mapE hk γ e a.pos.le a'.pos.le) (capF a k) (capF a' k) := near_of_eq (capF_mapE hk e hJ hS a a')

/-- The complex orientations for the loop `0` correspond to each other. -/
theorem glue_mapE_zeroOr (hk : 2 ≤ k) (e : d = d') (hJ : ∀ v, γ (J.J v) = J'.J (γ v)) (z : CapGap J (Mdl.zeroLoop V) d) (z' : CapGap J' (Mdl.zeroLoop V') d') (h : Near (mapE (show 2 ≤ k + 1 by omega) γ e z.pos.le z'.pos.le) (mapE hk γ e z.pos.le z'.pos.le) (capF z k) (capF z' k)) :
    glue h (zeroOr hk z) = zeroOr hk z' := by
  subst e
  exact glue_complex h _ _ _ _ _ _ (fun v => (jN_mapL (show 2 ≤ k + 1 by omega) (L := (γ : V →L[ℝ] V')) hJ v).symm) fun v => (jN_mapL hk (L := (γ : V →L[ℝ] V')) hJ v).symm

end Cyl

theorem Near.congr {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {T : FredholmOp E F} {S : FredholmOp G H} {A A' : E ≃L[ℝ] G} {Γ Γ' : F ≃L[ℝ] H} (h : Near A Γ T S) (hA : ∀ v, A v = A' v) (hΓ : ∀ v, Γ v = Γ' v) : Near A' Γ' T S := by
  obtain rfl : A = A' := ContinuousLinearEquiv.ext (funext hA)
  obtain rfl : Γ = Γ' := ContinuousLinearEquiv.ext (funext hΓ)
  exact h

/-! ## 2. The orientation -/

open EndSystem EndSystem.EndBundle

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B B' : W.EndBundle F} {A A' : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ}
  [DecidableEq W.Γ] [Fintype W.Γ] {𝓕 : B.PunctureFrames A} {𝓕' : B'.PunctureFrames A'}

/-- **The frame at `x` for the term with the loops `S_x`, `x ∈ s`.** -/
def Cuts.fr (𝒞 : Cuts 𝓕 hB hℓ m) (s : Finset W.Γ) (x : W.Γ) : B.Frame (𝓕.V x) (𝒞.term s) :=
  (𝓕.Φ x).withEnd (𝒞.term s) (if x ∈ s then (𝓕.Φ x).loop else Mdl.zeroLoop (𝓕.V x)) (by split_ifs; exacts [(𝓕.Φ x).gap, 𝓕.adm_zero x]) (by
    split_ifs with h
    · exact 𝓕.rest_term_notMem 𝒞.χ _ fun h' => Finset.mem_compl.1 h' h
    · exact 𝓕.rest_term_mem 𝒞.χ _ 𝒞.one (Finset.mem_compl.2 h))

theorem Cuts.zeroEnds (𝒞 : Cuts 𝓕 hB hℓ m) : ZeroEnds B (𝒞.term ∅) := fun x hx =>
  ⟨𝓕.V ⟨x, hx⟩, inferInstance, inferInstance, inferInstance, 𝒞.fr ∅ ⟨x, hx⟩, 𝓕.at_x ⟨x, hx⟩, 𝓕.mem ⟨x, hx⟩, by simp only [Cuts.fr, Frame.withEnd, Finset.notMem_empty, if_false]; rfl⟩

omit [DecidableEq W.Γ] [Fintype W.Γ] in
/-- **Orientations of the operators of the ends.** -/
abbrev EndOrs (𝓕 : B.PunctureFrames A) (m ℓ : ℕ) : Type _ := ∀ x : W.Γ, Or (capF (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (ℓ + m))

/-- **The orientations from which one starts**: the complex orientation for the loops `0`, the complex orientations of `C_0`, and those of the ends. -/
def surfStart (𝒞 : Cuts 𝓕 hB hℓ m) (h : IsCxMatched B) (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (u : EndOrs 𝓕 m ℓ) : (surfEx 𝒞 hA hE).Start :=
  ⟨surfCx m hB hℓ h (𝒞.isZeroOrder hA ∅) (𝒞.hasFrame hE ∅) 𝒞.zeroEnds, u, fun x => zeroOr (by omega) (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m (𝓕.adm_zero x))⟩

theorem cpt_univ (𝒞 : Cuts 𝓕 hB hℓ m) (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) : Cpt (crF m hB hℓ hA hE) ((surfEx 𝒞 hA hE).T Finset.univ) := (surfEx_univ 𝒞 hA hE).symm ▸ Cpt.refl _

/-- **`r` is the orientation of `D`** which is obtained from the orientations `u_x` of the ends and the complex orientation, for the order `l` of the punctures, the last one first. -/
def IsSurfOr (𝒞 : Cuts 𝓕 hB hℓ m) (h : IsCxMatched B) (hA : B.IsZeroOrder A) (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) (u : EndOrs 𝓕 m ℓ) (l : List W.Γ) (r : Or (crF m hB hℓ hA hE)) : Prop :=
  EndExchange.Glued (surfStart 𝒞 h hA hE u) l Finset.univ (tr (cpt_univ 𝒞 hA hE) r)

variable {𝒞 : Cuts 𝓕 hB hℓ m} {h : IsCxMatched B} {hA : B.IsZeroOrder A} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {u : EndOrs 𝓕 m ℓ} {l l' : List W.Γ} {r r' : Or (crF m hB hℓ hA hE)}

variable (𝒞 h hA hE u) in
/-- **Existence and uniqueness.** -/
theorem exists_unique_surfOr (hl : l.Nodup) (hl' : ∀ x, x ∈ l) : ∃! r, IsSurfOr 𝒞 h hA hE u l r := by
  have e : l.toFinset = Finset.univ := Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 (hl' x)
  obtain ⟨r, h1, h2⟩ := EndExchange.exists_unique_glued (surfStart 𝒞 h hA hE u) hl e
  have h3 : tr (cpt_univ 𝒞 hA hE) (tr (cpt_univ 𝒞 hA hE).symm r) = r := (tr_trans _ _ (Cpt.refl _) r).trans (tr_self _ r)
  refine ⟨tr (cpt_univ 𝒞 hA hE).symm r, ?_, fun q hq => tr_injective (cpt_univ 𝒞 hA hE) (h3.symm ▸ h2 _ hq)⟩
  change EndExchange.Glued _ _ _ (tr (cpt_univ 𝒞 hA hE) (tr (cpt_univ 𝒞 hA hE).symm r))
  rw [h3]; exact h1

theorem IsSurfOr.unique (h1 : IsSurfOr 𝒞 h hA hE u l r) (h2 : IsSurfOr 𝒞 h hA hE u l r') : r = r' := tr_injective (cpt_univ 𝒞 hA hE) (EndExchange.Glued.unique h1 h2)

lemma tr_sgZ {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {T S : FredholmOp E F} (h : Cpt T S) (n : ZMod 2) (r : Or T) : tr h (sgZ n r) = sgZ n (tr h r) := map_sgn (tr_injective h) _ r

/-- The parity of the operator of the end `x`. -/
def endPr (𝓕 : B.PunctureFrames A) (m ℓ : ℕ) (x : W.Γ) : ZMod 2 := (par (capF (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (ℓ + m)) : ZMod 2)

/-- **Another order of the punctures** changes the orientation by the Koszul sign of the parities of the ends. -/
theorem IsSurfOr.perm (hp : l.Perm l') (h1 : IsSurfOr 𝒞 h hA hE u l r) : IsSurfOr 𝒞 h hA hE u l' (sgZ (Weyl.koszulExp (endPr 𝓕 m ℓ) l l') r) := by
  change EndExchange.Glued _ _ _ (tr (cpt_univ 𝒞 hA hE) _)
  rw [tr_sgZ]; exact EndExchange.Glued.perm hp h1

/-- **Other orientations of the ends** change the orientation by the product of the signs. -/
theorem IsSurfOr.change (n : W.Γ → ZMod 2) (h1 : IsSurfOr 𝒞 h hA hE u l r) : IsSurfOr 𝒞 h hA hE (fun x => sgZ (n x) (u x)) l (sgZ (l.map n).sum r) := by
  have := EndExchange.Glued.change 0 n h1
  rw [zero_add, EndExchange.Start.sg, sgZ_zero] at this
  change EndExchange.Glued _ _ _ (tr (cpt_univ 𝒞 hA hE) _)
  rw [tr_sgZ]; exact this

end SFT.Orientation

import SFT.Building.MovingEquivariance

/-!
# Isomorphisms close to the identity between members of the family of surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Proposition 10.1; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

Let `ψ_n : S_{o_n} → S_{o'_n}` be isomorphisms of the glued surfaces, which need not preserve the additional marked points, with `o_n → 0`, `o'_n → 0`, and let the `ψ_n` converge to the
identity. Then for large `n` the map `ψ_n` is the germ `φ_{o,x}` of `MovingPoints.lean` at `(o_n, x_n)`, where `x_n = ψ_n⁻¹(z)` are the points which are mapped to the marked points.

* `FamilySystem.TendsId`: `ψ_n → Id`, off the discs.
* **`FamilySystem.TendsId.eq_germ`**: the statement. The composition `ψ_n ∘ φ_{o_n, x_n}⁻¹` is an isomorphism between members of the family, so it is a canonical one, given by an automorphism
  `h` of the marked surfaces, and `h` is close to the identity.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

variable {L : Type} {I : Type} [Finite I] {α : I → MarkedSurface L} {S : GluingSystem α} {T : FamilySystem S} {ι : Type} {𝒰 : Ultrafilter ι}

open ParamSystem

namespace FamilySystem

/-- **The isomorphisms `ψ_n : S_{o_n} → S_{o'_n}` converge to the identity**: points `q_n → p`, `p` off the discs, are mapped to points `q'_n → p`, and conversely. -/
structure TendsId (𝒰 : Ultrafilter ι) {o o' : ι → T.Par} (ψ : ∀ n, (multi (T.member (o n))).Iso (multi (T.member (o' n)))) : Prop where
  fwd : ∀ c, ∀ p ∉ (S.G c).𝒟.union, ∀ q : ι → (α c).X.S, Tendsto q 𝒰 (𝓝 p) →
    ∃ q' : ι → (α c).X.S, Tendsto q' 𝒰 (𝓝 p) ∧ ∀ᶠ n in 𝒰, (ψ n).φ (T.pr (o n) c (q n)) = T.pr (o' n) c (q' n)
  bwd : ∀ c, ∀ p ∉ (S.G c).𝒟.union, ∀ q' : ι → (α c).X.S, Tendsto q' 𝒰 (𝓝 p) →
    ∃ q : ι → (α c).X.S, Tendsto q 𝒰 (𝓝 p) ∧ ∀ᶠ n in 𝒰, (ψ n).φ (T.pr (o n) c (q n)) = T.pr (o' n) c (q' n)

variable {o o' : ι → T.Par} {ψ : ∀ n, (multi (T.member (o n))).Iso (multi (T.member (o' n)))}

lemma pr_inj (o : T.Par) {c : I} {p q : (α c).X.S} (hp : p ∉ (S.G c).𝒟.union) (hq : q ∈ (S.G c).𝒟.dom (T.plumb o c)) (h : T.pr o c p = T.pr o c q) : p = q := by
  have h1 : (S.G c).𝒟.proj (T.plumb o c) p = (S.G c).𝒟.proj (T.plumb o c) q := sigma_mk_injective (β := fun c => (S.G c).𝒟.Glued (T.plumb o c)) h
  rcases (proj_eq_iff (mem_dom_of_not_mem fun x hx => hp (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)) hq).1 h1 with h2 | ⟨x, h2⟩
  · exact h2
  · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h2.2.1⟩) hp

/-- **Isomorphisms close to the identity are given by the germs `φ_{o,x}`.** -/
theorem TendsId.eq_germ [∀ c, Fintype (α c).marks] (hα : ∀ c, (α c).Admissible) (hst : ∀ c, (α c).IsStable) (g : ∀ c, MovingGerm (T.F c)) (h : TendsId 𝒰 ψ)
    (ho : Tendsto o 𝒰 (𝓝 0)) {x : ι → ∀ c, (α c).marks → (α c).X.S} (hx : ∀ c i, Tendsto (fun n => x n c i) 𝒰 (𝓝 i.1))
    (hm : ∀ᶠ n in 𝒰, ∀ c i, (ψ n).φ (T.pr (o n) c (x n c i)) = T.pr (o' n) c i.1) :
    ∀ᶠ n in 𝒰, ∀ c, (g c).μ (movePar (T.F c) (o n c) (x n c)) = o' n c ∧
      ∀ y y', (g c).φ (movePar (T.F c) (o n c) (x n c)) ((S.G c).𝒟.proj (T.plumb (o n) c) y) =
        (S.G c).𝒟.proj ((T.F c).c .exponential ((g c).μ (movePar (T.F c) (o n c) (x n c)))) y' → (ψ n).φ (T.pr (o n) c y) = T.pr (o' n) c y' := by
  classical
  have hoc : ∀ c, Tendsto (fun n => o n c) 𝒰 (𝓝 0) := fun c => ((continuous_apply c).tendsto (0 : T.Par)).comp ho
  have hxc : ∀ c, Tendsto (fun n => x n c) 𝒰 (𝓝 Subtype.val) := fun c => tendsto_pi_nhds.2 (hx c)
  -- the parameters `(a, j, x)`
  have ht : ∀ c, Tendsto (fun n => movePar (T.F c) (o n c) (x n c)) 𝒰 (𝓝 ((T.F c).toDomainPar 0)) := fun c =>
    (continuousAt_movePar (T.F c) (((T.F c).smoothVia 0).continuousAt continuousAt_subtype_val)).tendsto.comp ((hoc c).prodMk_nhds (hxc c))
  have hsm : ∀ᶠ n in 𝒰, ∀ c, IsSmoothGermAt .exponential (markLabel (α c)) (T.F c) (g c).μ (g c).φ (movePar (T.F c) (o n c) (x n c)) :=
    eventually_all.2 fun c => (ht c).eventually (g c).smooth
  -- the canonical automorphisms
  have key : ∀ᶠ n in 𝒰, ∃ k : MultiAut α, (o' n = k • fun c => (g c).μ (movePar (T.F c) (o n c) (x n c))) ∧
      ∀ c, ∀ p ∈ (S.G c).𝒟.dom ((T.F c).c .exponential ((g c).μ (movePar (T.F c) (o n c) (x n c)))), ∀ c' q, k.app c p = ⟨c', q⟩ →
        ∀ ζ, (g c).φ (movePar (T.F c) (o n c) (x n c)) ζ = (S.G c).𝒟.proj ((T.F c).c .exponential ((g c).μ (movePar (T.F c) (o n c) (x n c)))) p →
          (ψ n).φ ⟨c, ζ⟩ = T.pr (o' n) c' q := by
    filter_upwards [hsm, hm] with n a1 a2
    choose χ hχ using fun c => (a1 c).iso
    let Χ : MultiIso (fun c => domSurf .exponential (markLabel (α c)) (movePar (T.F c) (o n c) (x n c))) (T.member fun c => (g c).μ (movePar (T.F c) (o n c) (x n c))) :=
      .ofPieces (Equiv.refl I) χ
    have hΨ : ∀ l, (ψ n).φ '' multiMarks (fun c => domSurf .exponential (markLabel (α c)) (movePar (T.F c) (o n c) (x n c))) l = multiMarks (T.member (o' n)) l := fun l => by
      have e1 : ∀ c (ζ : (S.G c).𝒟.Glued (T.plumb (o n) c)), (∃ i, markLabel (α c) i = l ∧ (S.G c).𝒟.proj (T.plumb (o n) c) (x n c i) = ζ) →
          (ψ n).φ ⟨c, ζ⟩ ∈ multiMarks (T.member (o' n)) l := by
        rintro c _ ⟨i, hi, rfl⟩
        have h2 : T.pr (o' n) c i.1 ∈ multiMarks (T.member (o' n)) l := ⟨i.1, by have := mem_markLabel (α c) i; rwa [hi] at this, rfl⟩
        rw [← a2 c i] at h2; exact h2
      have e2 : ∀ c (ζ : (S.G c).𝒟.Glued (T.plumb (o' n) c)), (∃ p ∈ (α c).P l, (S.G c).𝒟.proj (T.plumb (o' n) c) p = ζ) →
          (⟨c, ζ⟩ : (multi (T.member (o' n))).S) ∈ (ψ n).φ '' multiMarks (fun c => domSurf .exponential (markLabel (α c)) (movePar (T.F c) (o n c) (x n c))) l := by
        rintro c _ ⟨p, hp, rfl⟩
        rw [← image_markLabel (hα c) l] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        exact ⟨⟨c, (S.G c).𝒟.proj _ (x n c i)⟩, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, a2 c i⟩
      ext z
      constructor
      · rintro ⟨⟨c, ζ⟩, ⟨_, ⟨i, hi, rfl⟩, h3⟩, rfl⟩
        exact e1 c ζ ⟨i, hi, h3⟩
      · intro hz
        exact e2 z.1 z.2 hz
    let Ψ : MultiIso (fun c => domSurf .exponential (markLabel (α c)) (movePar (T.F c) (o n c) (x n c))) (T.member (o' n)) := ⟨ψ n, hΨ⟩
    obtain ⟨k, h1, h2⟩ := T.exists_eq_canon (Χ.symm.trans Ψ)
    refine ⟨k, h1, fun c p hp c' q hk ζ hζ => ?_⟩
    refine Eq.trans ?_ (h2 c p hp c' q hk)
    refine congrArg (ψ n).φ (Eq.trans (Χ.1.symm_φ_apply ⟨c, ζ⟩).symm ?_)
    exact congrArg Χ.1.symm.φ (congrArg (Sigma.mk c) ((hχ c ζ).trans hζ))
  have := finite_multiAut hst
  obtain ⟨k, hk⟩ := Ultrafilter.eventually_exists_iff.1 key
  -- the automorphism is the identity
  have hk1 : k = 1 := eq_of_eqOn_core (S := S) fun c p hp => by
    obtain ⟨Φ, b1, b2, b3⟩ := (g c).exists_lift_inv hp
    -- the coordinates of the points
    have hw : Tendsto (fun n => (((o n c).1, fun i => chartAt E2 i.1 (x n c i)) : MoveSpace (T.F c))) 𝒰 (𝓝 (moveZero (T.F c))) :=
      ((continuous_subtype_val.tendsto (0 : (T.F c).O)).comp (hoc c)).prodMk_nhds
        (tendsto_pi_nhds.2 fun i => ((chartAt E2 i.1).continuousAt (mem_chart_source E2 i.1)).tendsto.comp (hx c i))
    have hwt : ∀ᶠ n in 𝒰, moveTau (T.F c) (((o n c).1, fun i => chartAt E2 i.1 (x n c i)) : MoveSpace (T.F c)) = movePar (T.F c) (o n c) (x n c) := by
      have h1 : ∀ᶠ n in 𝒰, ∀ i, x n c i ∈ (chartAt E2 i.1).source := eventually_all.2 fun i => (hx c i).eventually ((chartAt E2 i.1).open_source.mem_nhds (mem_chart_source E2 i.1))
      filter_upwards [h1] with n a
      exact congrArg₂ (movePar (T.F c)) (moveO_eq (T.F c) (w := ((o n c).1, _)) (o n c).2) (funext fun i => (chartAt E2 i.1).left_inv (a i))
    have hwp := hw.prodMk_nhds (tendsto_const_nhds (x := p) (f := (𝒰 : Filter ι)))
    have hy : Tendsto (fun n => Φ (((o n c).1, fun i => chartAt E2 i.1 (x n c i)), p)) 𝒰 (𝓝 p) := by
      have := b1.self_of_nhds.continuousAt.tendsto.comp hwp
      rwa [b2] at this
    obtain ⟨q', hq', hψ⟩ := h.fwd c p hp _ hy
    obtain ⟨⟨c', q⟩, hq⟩ : ∃ z, k.app c p = z := ⟨_, rfl⟩
    have hU : (S.G c).𝒟.unionᶜ ∈ 𝓝 p := (S.G c).𝒟.isClosed_union.isOpen_compl.mem_nhds hp
    have key2 : ∀ᶠ n in 𝒰, ∃ e : c' = c, e ▸ q = q' n := by
      filter_upwards [hk, hwp.eventually b3, hwt, hψ, (ht c).eventually (g c).inv_apply, hq'.eventually hU] with n a1 a2 a3 a4 a5 a6
      have hd : ∀ a, p ∈ (S.G c).𝒟.dom a := fun a => mem_dom_of_not_mem fun x hx => hp (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
      have e1 : ∀ τ, τ = movePar (T.F c) (o n c) (x n c) → ∀ y, (S.G c).𝒟.proj (GluingProfile.exponential.par τ.1) y =
          (g c).inv τ ((S.G c).𝒟.proj ((T.F c).c .exponential ((g c).μ τ)) p) → (g c).φ (movePar (T.F c) (o n c) (x n c)) ((S.G c).𝒟.proj (T.plumb (o n) c) y) =
            (S.G c).𝒟.proj ((T.F c).c .exponential ((g c).μ (movePar (T.F c) (o n c) (x n c)))) p := by
        rintro τ rfl y hy
        exact (congrArg _ hy).trans (a5.2 _)
      have e2 := a1.2 c p (hd _) c' q hq _ (e1 _ a3 _ a2.2)
      have e3 : T.pr (o' n) c' q = T.pr (o' n) c (q' n) := e2.symm.trans a4
      obtain rfl : c' = c := congrArg Sigma.fst e3
      refine ⟨rfl, ?_⟩
      -- `q` lies off the discs, as `k` maps discs to discs
      refine (pr_inj (o' n) a6 (mem_dom_of_not_mem fun x hx => ?_) e3.symm).symm
      have h1 : k.perm c' = c' := k.perm_eq hq
      have h2 : (k.pieceTo h1).φ p = q := sigma_mk_injective (β := fun c => (α c).X.S) ((k.app_eq_pieceTo h1 p).symm.trans hq)
      rw [← h2] at hx
      have h3 : (k.pieceTo h1).φ p ∈ (S.G c').𝒟.union := mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩
      rw [← S.mapsDisks (k.pieceTo h1)] at h3
      obtain ⟨p', h4, h5⟩ := h3
      exact hp ((k.pieceTo h1).φ.injective h5 ▸ h4)
    obtain ⟨n₀, e, -⟩ := key2.exists
    subst e
    have h3 : q = p := tendsto_nhds_unique (l := (𝒰 : Filter ι)) (tendsto_const_nhds.congr' (key2.mono fun n ⟨_, h⟩ => h)) hq'
    rw [hq, h3]; rfl
  rw [hk1] at hk
  filter_upwards [hk] with n a c
  have e1 : o' n c = (g c).μ (movePar (T.F c) (o n c) (x n c)) := by rw [a.1, one_smul]
  refine ⟨e1.symm, fun y y' hy => ?_⟩
  -- `y'` may be replaced by a point of the domain
  obtain ⟨y'', h1, h2⟩ := GluingRel.exists_rep (G := (S.G c).𝒟.plumb ((T.F c).c .exponential ((g c).μ (movePar (T.F c) (o n c) (x n c)))))
    ((S.G c).𝒟.proj ((T.F c).c .exponential ((g c).μ (movePar (T.F c) (o n c) (x n c)))) y')
  refine (a.2 c y'' h1 c y'' rfl _ (hy.trans h2.symm)).trans (congrArg (Sigma.mk c) ?_)
  change (S.G c).𝒟.proj ((T.F c).c .exponential (o' n c)) y'' = (S.G c).𝒟.proj ((T.F c).c .exponential (o' n c)) y'
  rw [e1]; exact h2

end FamilySystem

end SFT

import SFT.Building.NearIdentity

/-!
# Isomorphisms close to the identity, near a general member of the family of surfaces

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Proposition 10.1 and §18.3; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.19.

`NearIdentity.lean` treats isomorphisms `ψ_n : S_{o_n} → S_{o'_n}` which converge to the identity, for `o_n → 0`. Here `o_n → o₀` for a parameter `o₀` at which the germs `φ_{o,x}` are defined, with `φ_{o₀,z} = Id`.
This is used for buildings which are only visibly near each other: their limit is a point of the chart, but not the centre.

* **`FamilySystem.TendsId.eq_germ_at`**: for large `n` the map `ψ_n` is the germ `φ_{o_n,x_n}`, where `x_n = ψ_n⁻¹(z)` are the points which are mapped to the marked points.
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

variable {o o' : ι → T.Par} {ψ : ∀ n, (multi (T.member (o n))).Iso (multi (T.member (o' n)))}

/-- **The conditions on the germs `φ_{o,x}` at the parameter `o₀`**: they are smooth near `(o₀, z)`, and `φ_{o₀,z} = Id`. -/
structure GermAt (g : ∀ c, MovingGerm (T.F c)) (o₀ : T.Par) : Prop where
  smooth : ∀ c, ∀ᶠ t in 𝓝 ((T.F c).toDomainPar (o₀ c)), IsSmoothGermAt .exponential (markLabel (α c)) (T.F c) (g c).μ (g c).φ t
  ident : ∀ c, (g c).μ ((T.F c).toDomainPar (o₀ c)) = o₀ c ∧
    ∀ p ∈ (T.F c).𝒟.dom ((T.F c).c .exponential (o₀ c)), (g c).φ ((T.F c).toDomainPar (o₀ c)) ((T.F c).𝒟.proj ((T.F c).c .exponential (o₀ c)) p) =
      (T.F c).𝒟.proj ((T.F c).c .exponential ((g c).μ ((T.F c).toDomainPar (o₀ c)))) p

/-- The conditions hold at the centre. -/
theorem germAt_zero (g : ∀ c, MovingGerm (T.F c)) : GermAt g (0 : T.Par) := ⟨fun c => (g c).smooth, fun c => (g c).ident.self_of_nhds⟩

theorem continuousAt_movePar_at {c : I} (F : LocalFamily (α c)) (o₀ : F.O) : ContinuousAt (fun z : F.O × ((α c).marks → (α c).X.S) => movePar F z.1 z.2) (o₀, Subtype.val) := by
  have h1 : ContinuousAt (fun z : F.O × ((α c).marks → (α c).X.S) => F.toDomainPar z.1) (o₀, Subtype.val) :=
    ContinuousAt.comp (f := Prod.fst) (g := F.toDomainPar) (x := ((o₀ : F.O), (Subtype.val : (α c).marks → (α c).X.S))) ((F.smoothVia o₀).continuousAt continuousAt_subtype_val) continuousAt_fst
  exact (continuousAt_fst.comp h1).prodMk ((continuousAt_fst.comp (continuousAt_snd.comp h1)).prodMk continuousAt_snd)

theorem tendsto_movePar {o₀ : T.Par} (ho : Tendsto o 𝒰 (𝓝 o₀)) {x : ι → ∀ c, (α c).marks → (α c).X.S} (hx : ∀ c i, Tendsto (fun n => x n c i) 𝒰 (𝓝 i.1)) (c : I) :
    Tendsto (fun n => movePar (T.F c) (o n c) (x n c)) 𝒰 (𝓝 ((T.F c).toDomainPar (o₀ c))) :=
  (continuousAt_movePar_at (T.F c) (o₀ c)).tendsto.comp
    ((((continuous_apply c).tendsto o₀).comp ho).prodMk_nhds (tendsto_pi_nhds.2 (hx c)))

/-- **Isomorphisms close to the identity are given by the germs `φ_{o,x}`**, near a general parameter `o₀`. -/
theorem TendsId.eq_germ_at [∀ c, Fintype (α c).marks] (hα : ∀ c, (α c).Admissible) (hst : ∀ c, (α c).IsStable) (g : ∀ c, MovingGerm (T.F c)) (h : TendsId 𝒰 ψ) {o₀ : T.Par} (hg : GermAt g o₀)
    (ho : Tendsto o 𝒰 (𝓝 o₀)) {x : ι → ∀ c, (α c).marks → (α c).X.S} (hx : ∀ c i, Tendsto (fun n => x n c i) 𝒰 (𝓝 i.1))
    (hm : ∀ᶠ n in 𝒰, ∀ c i, (ψ n).φ (T.pr (o n) c (x n c i)) = T.pr (o' n) c i.1) :
    ∀ᶠ n in 𝒰, ∀ c, (g c).μ (movePar (T.F c) (o n c) (x n c)) = o' n c ∧
      ∀ y y', (g c).φ (movePar (T.F c) (o n c) (x n c)) ((S.G c).𝒟.proj (T.plumb (o n) c) y) =
        (S.G c).𝒟.proj ((T.F c).c .exponential ((g c).μ (movePar (T.F c) (o n c) (x n c)))) y' → (ψ n).φ (T.pr (o n) c y) = T.pr (o' n) c y' := by
  classical
  have ht := tendsto_movePar ho hx
  have hsm : ∀ᶠ n in 𝒰, ∀ c, IsSmoothGermAt .exponential (markLabel (α c)) (T.F c) (g c).μ (g c).φ (movePar (T.F c) (o n c) (x n c)) :=
    eventually_all.2 fun c => (ht c).eventually (hg.smooth c)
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
      ext z
      constructor
      · rintro ⟨⟨c, ζ⟩, ⟨_, ⟨i, hi, rfl⟩, h3⟩, rfl⟩
        have h2 : T.pr (o' n) c i.1 ∈ multiMarks (T.member (o' n)) l := ⟨i.1, by have := mem_markLabel (α c) i; rwa [hi] at this, rfl⟩
        rw [← a2 c i] at h2
        have h4 : (⟨c, ζ⟩ : (multi (T.member (o n))).S) = T.pr (o n) c (x n c i) := congrArg (Sigma.mk c) h3.symm
        exact (congrArg (fun z => (ψ n).φ z ∈ multiMarks (T.member (o' n)) l) h4).mpr h2
      · obtain ⟨c, ζ⟩ := z
        rintro ⟨p, hp, h3⟩
        rw [← image_markLabel (hα c) l] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        exact ⟨⟨c, (S.G c).𝒟.proj _ (x n c i)⟩, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, (a2 c i).trans (congrArg (Sigma.mk c) h3)⟩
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
    have hd : ∀ {c} {p : (α c).X.S}, p ∉ (S.G c).𝒟.union → ∀ a, p ∈ (S.G c).𝒟.dom a := fun hp a => mem_dom_of_not_mem fun x hx => hp (mem_union.2 ⟨x, disk_subset_cdisk _ _ hx⟩)
    have hU : (S.G c).𝒟.unionᶜ ∈ 𝓝 p := (S.G c).𝒟.isClosed_union.isOpen_compl.mem_nhds hp
    have hn : p ∉ nodalPts (α c).X := fun hn => hp (mem_union.2 ⟨⟨p, hn⟩, self_mem_cdisk ⟨p, hn⟩ zero_le_one⟩)
    obtain ⟨Φ, b1, b2, b3⟩ := (hg.smooth c).self_of_nhds.coreContinuousAt p (hd hp _) hn
    -- `Φ(o₀, z, p) = p`
    have b4 : Φ ((T.F c).toDomainPar (o₀ c), p) = p := by
      obtain ⟨c1, c2⟩ := b3.self_of_nhds
      have c3 := c2.trans ((hg.ident c).2 p (hd hp _))
      rcases (proj_eq_iff (hd hp _) c1).1 c3.symm with h1 | ⟨x, h1⟩
      · exact h1.symm
      · exact absurd (mem_union.2 ⟨x, disk_subset_cdisk _ _ h1.2.1⟩) hp
    have hp1 : Tendsto (fun n => (movePar (T.F c) (o n c) (x n c), p)) 𝒰 (𝓝 ((T.F c).toDomainPar (o₀ c), p)) := (ht c).prodMk_nhds tendsto_const_nhds
    have hy : Tendsto (fun n => Φ (movePar (T.F c) (o n c) (x n c), p)) 𝒰 (𝓝 p) := by
      have := b1.tendsto.comp hp1
      rwa [b4] at this
    obtain ⟨q', hq', hψ⟩ := h.fwd c p hp _ tendsto_const_nhds
    obtain ⟨c', hc'⟩ : ∃ c', k.perm c = c' := ⟨_, rfl⟩
    have happ : ∀ y, k.app c y = ⟨c', (k.pieceTo hc').φ y⟩ := fun y => k.app_eq_pieceTo hc' y
    have hoff : ∀ {y}, y ∉ (S.G c).𝒟.union → (k.pieceTo hc').φ y ∉ (S.G c').𝒟.union := fun {y} hy h3 => by
      rw [← S.mapsDisks (k.pieceTo hc')] at h3
      obtain ⟨y', h4, h5⟩ := h3
      exact hy ((k.pieceTo hc').φ.injective h5 ▸ h4)
    have key2 : ∀ᶠ n in 𝒰, (⟨c', (k.pieceTo hc').φ (Φ (movePar (T.F c) (o n c) (x n c), p))⟩ : Σ c, (α c).X.S) = ⟨c, q' n⟩ := by
      filter_upwards [hk, hp1.eventually b3, hψ, hy.eventually hU, hq'.eventually hU] with n a1 a2 a3 a4 a5
      have e2 := a1.2 c _ a2.1 c' _ (happ _) _ a2.2.symm
      have e3 := e2.symm.trans a3
      have e4 : c' = c := congrArg Sigma.fst e3
      have e5 := hoff a4
      revert e3 e5
      generalize (k.pieceTo hc').φ (Φ (movePar (T.F c) (o n c) (x n c), p)) = w
      clear * - e4 a5 hd
      subst e4
      exact fun e3 e5 => congrArg (Sigma.mk c') (pr_inj (o' n) e5 (hd a5 _) e3)
    obtain ⟨n₀, hn₀⟩ := key2.exists
    have hcc : c' = c := congrArg Sigma.fst hn₀
    have hs : ∀ c₁, Continuous fun y : (α c₁).X.S => (⟨c₁, y⟩ : Σ c, (α c).X.S) := fun c₁ => continuous_sigmaMk (σ := fun c => (α c).X.S)
    have h2 : Tendsto (fun n => (⟨c', (k.pieceTo hc').φ (Φ (movePar (T.F c) (o n c) (x n c), p))⟩ : Σ c, (α c).X.S)) 𝒰 (𝓝 ⟨c', (k.pieceTo hc').φ p⟩) :=
      (((hs c').comp (k.pieceTo hc').φ.continuous).tendsto p).comp hy
    have h3 : Tendsto (fun n => (⟨c, q' n⟩ : Σ c, (α c).X.S)) 𝒰 (𝓝 ⟨c, p⟩) := ((hs c).tendsto p).comp hq'
    have hT : T2Space (Σ c, (α c).X.S) := inferInstance
    have h4 : (⟨c', (k.pieceTo hc').φ p⟩ : Σ c, (α c).X.S) = ⟨c, p⟩ := tendsto_nhds_unique h2 (h3.congr' (key2.mono fun n h => h.symm))
    exact (happ p).trans h4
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

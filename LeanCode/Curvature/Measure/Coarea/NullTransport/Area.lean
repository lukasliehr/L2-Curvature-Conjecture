import Curvature.Measure.Coarea.NullTransport.Derivative
import Curvature.Measure.Coarea.NullTransport.Pairing
import Curvature.Measure.Coarea.Transported
import Curvature.Geometry.Temporal.Density

/-!
# Transport of the section area

`sc:coarea:area-transport`. A smooth family of charts of the sections
`P_{r,s}`, carried by `nL` for `r` in an interval, satisfies
`∂_r γ_AB = 2nχ_AB` and `∂_r J = nτJ`. The derivatives are taken within the
interval, so that they are one-sided at included endpoints. The equations
apply to every transported chart.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Coarea
open NullSetting

variable {E V H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {g : BilinearField I M} {J : Time.Domain} {t u : M → ℝ}
    {P : J → Type*} [∀ r, TopologicalSpace (P r)] [∀ r, ChartedSpace V (P r)]
    {j : ∀ r, P r → M} (h : NullSetting (V := V) I g J t P j u) [IsManifold I ∞ M]

local notation "B" => 𝓘(ℝ,ℝ × Plane)
local notation "D" => 𝓘(ℝ,Plane)

omit [IsManifold I ∞ M] in
/-- Section charts carried by the optical generator. The immersion property
holds when `Ψ(r,·)` is a diffeomorphism onto an open part of `P_{r,s}`. -/
structure SectionFlow (h : NullSetting (V := V) I g J t P j u) (s : ℝ) (A : Set ℝ)
    (W : Set Plane) (Ψ : ℝ × Plane → M) : Prop where
  optical : h.Optical
  interval : A.OrdConnected
  proper : (interior A).Nonempty
  subset : A ⊆ J.carrier
  isOpen : IsOpen W
  smooth : ContMDiffOn B I ∞ Ψ (A ×ˢ W)
  time : ∀ r ∈ A, ∀ y ∈ W, t (Ψ (r,y)) = r
  label : ∀ r ∈ A, ∀ y ∈ W, u (Ψ (r,y)) = s
  velocity : ∀ r ∈ interior A, ∀ y ∈ W,
    mfderiv 𝓘(ℝ,ℝ) I (fun a => Ψ (a,y)) r (1:ℝ) = h.n (Ψ (r,y)) • h.L (Ψ (r,y))
  immersion : ∀ r ∈ A, ∀ y ∈ W, Function.Injective (mfderiv D I (fun x => Ψ (r,x)) y)

namespace SectionFlow

/-- The coordinate field `E_A = ∂_{y^A} Ψ`. -/
def column (I : ModelWithCorners ℝ E H) (Ψ : ℝ × Plane → M) (r : ℝ) (y : Plane) (i : Fin 2) :
    TangentSpace I (Ψ (r,y)) :=
  mfderiv D I (fun x => Ψ (r,x)) y (TransportedChart.basis i)

/-- `γ_AB = g(E_A,E_B)`. -/
def gram (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (Ψ : ℝ × Plane → M) (r : ℝ)
    (y : Plane) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i k => g (Ψ (r,y)) (column I Ψ r y i) (column I Ψ r y k)

/-- `χ_AB = χ(E_A,E_B)`. -/
def second (h : NullSetting (V := V) I g J t P j u) (Ψ : ℝ × Plane → M) (r : ℝ) (y : Plane) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  letI := tangent_finite I (Ψ (r,y))
  Matrix.of fun i k =>
    Curvature.Optical.bilinear (h.chi (Ψ (r,y))) (column I Ψ r y i) (column I Ψ r y k)

/-- `J = √det γ`. -/
def area (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (Ψ : ℝ × Plane → M) (r : ℝ)
    (y : Plane) : ℝ := √(gram I g Ψ r y).det

variable {h} {s : ℝ} {A : Set ℝ} {W : Set Plane} {Ψ : ℝ × Plane → M} (F : SectionFlow h s A W Ψ)
    {r : ℝ} {y : Plane}
include F

omit [IsManifold I ∞ M] in
theorem unique_time : UniqueDiffOn ℝ A :=
  uniqueDiffOn_convex F.interval.convex F.proper

omit [IsManifold I ∞ M] in
theorem unique : UniqueDiffOn ℝ (A ×ˢ W) := F.unique_time.prod F.isOpen.uniqueDiffOn

omit [IsManifold I ∞ M] in
theorem dense (hr : r ∈ A) : r ∈ closure (interior A) := by
  have hc : Convex ℝ A := F.interval.convex
  rw [hc.closure_interior_eq_closure_of_nonempty_interior F.proper]
  exact subset_closure hr

omit [IsManifold I ∞ M] in
theorem dense_prod (hr : r ∈ A) (hy : y ∈ W) : (r,y) ∈ closure (interior (A ×ˢ W)) := by
  rw [interior_prod_eq,closure_prod_eq]
  exact ⟨F.dense hr,F.isOpen.interior_eq.symm ▸ subset_closure hy⟩

omit [IsManifold I ∞ M] in
/-- The derivative within the set in the time direction is one-sided. -/
theorem time_part (hr : r ∈ A) (hy : y ∈ W) (a : ℝ) :
    mfderivWithin B I Ψ (A ×ˢ W) (r,y) ((a,0) : ℝ × Plane) =
      mfderivWithin 𝓘(ℝ,ℝ) I (fun a => Ψ (a,y)) A r a := by
  have hd := ((F.smooth (r,y) ⟨hr,hy⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h₁ : HasMFDerivWithinAt 𝓘(ℝ,ℝ) B (fun a : ℝ => (a,y)) A r
      (ContinuousLinearMap.inl ℝ ℝ Plane) :=
    (hasFDerivAt_prodMk_left r y).hasFDerivWithinAt.hasMFDerivWithinAt
  have hm : MapsTo (fun a : ℝ => (a,y)) A (A ×ˢ W) := fun a ha => ⟨ha,hy⟩
  have e₁ := (hd.comp r h₁ hm).mfderivWithin
    (F.unique_time r hr).uniqueMDiffWithinAt
  exact (DFunLike.congr_fun e₁ a).symm

omit [IsManifold I ∞ M] in
/-- In the section directions it is the derivative of the section chart. -/
theorem space_part (hr : r ∈ A) (hy : y ∈ W) (v : Plane) :
    mfderivWithin B I Ψ (A ×ˢ W) (r,y) ((0,v) : ℝ × Plane) =
      mfderiv D I (fun x => Ψ (r,x)) y v := by
  have hd := ((F.smooth (r,y) ⟨hr,hy⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h₂ : HasMFDerivWithinAt D B (fun x : Plane => (r,x)) W y
      (ContinuousLinearMap.inr ℝ ℝ Plane) :=
    (hasFDerivAt_prodMk_right r y).hasFDerivWithinAt.hasMFDerivWithinAt
  have hm : MapsTo (fun x : Plane => (r,x)) W (A ×ˢ W) := fun x hx => ⟨hr,hx⟩
  have e₂ := ((hd.comp y h₂ hm).hasMFDerivAt
    (F.isOpen.mem_nhds hy)).mfderiv
  exact (DFunLike.congr_fun e₂ v).symm

omit [IsManifold I ∞ M] in
theorem column_eq (hr : r ∈ A) (hy : y ∈ W) (i : Fin 2) :
    mfderivWithin B I Ψ (A ×ˢ W) (r,y) ((0,TransportedChart.basis i) : ℝ × Plane) =
      column I Ψ r y i := F.space_part hr hy _

/-- `∂_r Ψ = (nL)∘Ψ` on the whole set, one-sided at included endpoints. -/
theorem velocity_within (hr : r ∈ A) (hy : y ∈ W) :
    mfderivWithin 𝓘(ℝ,ℝ) I (fun a => Ψ (a,y)) A r (1:ℝ) =
      h.n (Ψ (r,y)) • h.L (Ψ (r,y)) := by
  have hY : SmoothField I (h.n • h.L) := smooth_smul_field h.smooth_n h.smooth_L
  let a := Ψ (r,y)
  let χ := extChartAt I a
  have ha : a ∈ χ.source := mem_extChartAt_source a
  obtain ⟨X,O,C⟩ := hY a a ha
  have hm : (r,y) ∈ A ×ˢ W := ⟨hr,hy⟩
  have hψ : ContDiffWithinAt ℝ ∞ (χ ∘ Ψ) (A ×ˢ W) (r,y) := by
    have h₁ : ContMDiffAt I 𝓘(ℝ,E) ∞ χ (Ψ (r,y)) := contMDiffAt_extChartAt
    exact (h₁.comp_contMDiffWithinAt _ (F.smooth _ hm)).contDiffWithinAt
  have hsrc : ∀ᶠ w in 𝓝[A ×ˢ W] (r,y), Ψ w ∈ χ.source :=
    (F.smooth _ hm).continuousWithinAt (extChartAt_source_mem_nhds (I := I) a)
  have hO : ∀ᶠ w in 𝓝[A ×ˢ W] (r,y), (χ ∘ Ψ) w ∈ O :=
    hψ.continuousWithinAt (C.isOpen.mem_nhds C.mem)
  have hle : 𝓝[interior A ×ˢ W] (r,y) ≤ 𝓝[A ×ˢ W] (r,y) :=
    nhdsWithin_mono _ (prod_mono interior_subset subset_rfl)
  have hne : (𝓝[interior A ×ˢ W] (r,y)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot,closure_prod_eq]
    exact ⟨F.dense hr,subset_closure hy⟩
  have h₁ : Tendsto (fun w => fderivWithin ℝ (χ ∘ Ψ) (A ×ˢ W) w ((1:ℝ),(0:Plane)))
      (𝓝[interior A ×ˢ W] (r,y))
      (𝓝 (fderivWithin ℝ (χ ∘ Ψ) (A ×ˢ W) (r,y) ((1:ℝ),(0:Plane)))) := by
    have hc := (hψ.fderivWithin_right F.unique (m := ∞) (by simp) hm).continuousWithinAt
    exact (((ContinuousLinearMap.apply ℝ E ((1:ℝ),(0:Plane))).continuous.tendsto _).comp
      hc.tendsto).mono_left hle
  have h₂ : Tendsto (fun w => X ((χ ∘ Ψ) w)) (𝓝[interior A ×ˢ W] (r,y))
      (𝓝 (X ((χ ∘ Ψ) (r,y)))) :=
    ((C.smooth.continuousOn.continuousAt (C.isOpen.mem_nhds C.mem)).tendsto.comp
      hψ.continuousWithinAt.tendsto).mono_left hle
  have he : (fun w => fderivWithin ℝ (χ ∘ Ψ) (A ×ˢ W) w ((1:ℝ),(0:Plane)))
      =ᶠ[𝓝[interior A ×ˢ W] (r,y)] fun w => X ((χ ∘ Ψ) w) := by
    filter_upwards [hle hsrc,hle hO,self_mem_nhdsWithin] with w hw hw' hw₀
    have hi : w ∈ A ×ˢ W := ⟨interior_subset hw₀.1,hw₀.2⟩
    rw [chart_derivative F.unique F.smooth a hi hw,F.time_part hi.1 hi.2,
      mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hw₀.1),
      F.velocity w.1 hw₀.1 w.2 hw₀.2]
    exact (C.eval hw hw').symm
  have hE := tendsto_nhds_unique_of_eventuallyEq h₁ h₂ he
  rw [chart_derivative F.unique F.smooth a hm ha,F.time_part hr hy] at hE
  apply (chartD_invertible I ha).injective
  exact hE.trans (C.eval ha C.mem)

theorem velocity_joint : ∀ w ∈ A ×ˢ W, mfderivWithin B I Ψ (A ×ˢ W) w ((1:ℝ),(0:Plane)) =
    (h.n • h.L) (Ψ w) := by
  rintro ⟨r,y⟩ ⟨hr,hy⟩
  exact (F.time_part hr hy 1).trans (F.velocity_within hr hy)

/-- The coordinate fields are tangent to the sections. -/
theorem column_mem (hr : r ∈ A) (hy : y ∈ W) (v : Plane) :
    mfderiv D I (fun x => Ψ (r,x)) y v ∈ (h.screen (Ψ (r,y))).plane := by
  have hd : MDifferentiableAt D I (fun x => Ψ (r,x)) y := by
    have h₂ : ContMDiffOn D B ∞ (fun x : Plane => (r,x)) W :=
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn
    exact ((F.smooth.comp h₂ fun x hx => ⟨hr,hx⟩).contMDiffAt
      (F.isOpen.mem_nhds hy)).mdifferentiableAt (by simp)
  have hc {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ,ℝ) f (Ψ (r,y))) (c : ℝ)
      (he : ∀ x ∈ W, f (Ψ (r,x)) = c) :
      mvfderiv I f (Ψ (r,y)) (mfderiv D I (fun x => Ψ (r,x)) y v) = 0 := by
    have h₁ := mfderiv_comp y hf hd
    have h₂ : (f ∘ fun x => Ψ (r,x)) =ᶠ[𝓝 y] fun _ => c :=
      (F.isOpen.eventually_mem hy).mono he
    rw [h₂.mfderiv_eq,mfderiv_const] at h₁
    exact (DFunLike.congr_fun h₁ v).symm
  exact (h.screen_iff _ _).mpr ⟨hc (h.clock.mdifferentiable one_ne_zero _) r (F.time r hr),
    hc (h.smooth_u.mdifferentiable _) s (F.label r hr)⟩

/-- `∂_r γ_AB = 2nχ_AB`. -/
theorem gram_transport (hr : r ∈ A) (hy : y ∈ W) (i k : Fin 2) :
    HasDerivWithinAt (fun a => gram I g Ψ a y i k)
      (2 * h.n (Ψ (r,y)) * second h Ψ r y i k) A r := by
  letI := tangent_finite I (Ψ (r,y))
  have hm : (r,y) ∈ A ×ˢ W := ⟨hr,hy⟩
  have hY : SmoothField I (h.n • h.L) := smooth_smul_field h.smooth_n h.smooth_L
  obtain ⟨Q,hQ,he⟩ := flow_metric h.metric.toSmoothMetric hY F.unique hm (F.dense_prod hr hy)
    F.smooth (eventually_nhdsWithin_of_forall F.velocity_joint)
    ((0:ℝ),TransportedChart.basis i) ((0:ℝ),TransportedChart.basis k)
  have h₁ : HasDerivWithinAt (fun a : ℝ => (a,y)) ((1:ℝ),(0:Plane)) A r :=
    ((hasDerivAt_id r).prodMk (hasDerivAt_const r y)).hasDerivWithinAt
  have h₂ := hQ.comp_hasDerivWithinAt r h₁ fun a ha => (⟨ha,hy⟩ : (a,y) ∈ A ×ˢ W)
  have hmem (l : Fin 2) : column I Ψ r y l ∈ (h.screen (Ψ (r,y))).plane :=
    F.column_mem hr hy _
  have hD (v w : TangentSpace I (Ψ (r,y))) (hw : w ∈ (h.screen (Ψ (r,y))).plane) :
      g (Ψ (r,y)) (h.metric.toSmoothMetric.vectorDerivative (h.n • h.L) (Ψ (r,y)) v) w =
        h.n (Ψ (r,y)) * g (Ψ (r,y)) (h.der h.L (Ψ (r,y)) v) w := by
    have h₀ : g (Ψ (r,y)) (h.L (Ψ (r,y))) w = 0 := by
      rw [L,map_add,add_apply]
      exact (congrArg₂ (· + ·) hw.1 hw.2).trans (add_zero _)
    have hs := connection_smul h.metric.toSmoothMetric h.smooth_n h.smooth_L (Ψ (r,y)) v
    refine (congrArg (fun x => g (Ψ (r,y)) x w) hs).trans ?_
    rw [map_add,add_apply,map_smul,smul_apply,h₀,smul_zero,zero_add,map_smul,smul_apply,
      smul_eq_mul]
  have hχ (l m : Fin 2) : g (Ψ (r,y)) (h.der h.L (Ψ (r,y)) (column I Ψ r y l))
      (column I Ψ r y m) = second h Ψ r y l m := (h.chi_apply (hmem l) (hmem m)).symm
  have hval : Q ((1:ℝ),(0:Plane)) = 2 * h.n (Ψ (r,y)) * second h Ψ r y i k := by
    rw [he,F.column_eq hr hy,F.column_eq hr hy,h.metric.symm (Ψ (r,y)) (column I Ψ r y i),
      hD _ _ (hmem k),hD _ _ (hmem i),hχ,hχ]
    have hs : second h Ψ r y k i = second h Ψ r y i k := h.chi_symm F.optical _ _ _
    rw [hs]
    ring
  rw [hval] at h₂
  refine h₂.congr (fun a ha => ?_) ?_
  · change _ = g (Ψ (a,y)) (mfderivWithin B I Ψ (A ×ˢ W) (a,y) _) _
    rw [F.column_eq ha hy,F.column_eq ha hy]
    rfl
  · change _ = g (Ψ (r,y)) (mfderivWithin B I Ψ (A ×ˢ W) (r,y) _) _
    rw [F.column_eq hr hy,F.column_eq hr hy]
    rfl

/-- The coordinate fields form a basis of the section tangent space. -/
theorem exists_basis (hr : r ∈ A) (hy : y ∈ W) :
    ∃ c : Basis (Fin 2) ℝ (h.screen (Ψ (r,y))).plane, ∀ i, (c i).val = column I Ψ r y i := by
  letI := tangent_finite I (Ψ (r,y))
  let L : Plane →ₗ[ℝ] (h.screen (Ψ (r,y))).plane :=
    (mfderiv D I (fun x => Ψ (r,x)) y).toLinearMap.codRestrict _ (F.column_mem hr hy)
  have hL : LinearMap.ker L = ⊥ := by
    refine LinearMap.ker_eq_bot.mpr fun v w he => F.immersion r hr y hy ?_
    exact congrArg Subtype.val he
  have hi : LinearIndependent ℝ (L ∘ TransportedChart.basis.toBasis) :=
    TransportedChart.basis.toBasis.linearIndependent.map' L hL
  have hd : Fintype.card (Fin 2) = finrank ℝ (h.screen (Ψ (r,y))).plane := by
    rw [(h.screen_valid _).finrank_plane,tangent_finrank,h.dimension]
    rfl
  refine ⟨basisOfLinearIndependentOfCardEqFinrank' _ hi hd,fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']
  rfl

theorem gram_positive (hr : r ∈ A) (hy : y ∈ W) : (gram I g Ψ r y).PosDef := by
  obtain ⟨c,hc⟩ := F.exists_basis hr hy
  have he : gram I g Ψ r y = Matrix.of fun i k => (h.screen (Ψ (r,y))).gamma (c i) (c k) := by
    ext i k
    change g (Ψ (r,y)) _ _ = g (Ψ (r,y)) (c i).val (c k).val
    rw [hc,hc]
  rw [he]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · ext i k
    exact (h.metric.symm _ _ _)
  · have hv : (∑ i, x i • c i) ≠ 0 := fun h₀ =>
      hx (funext fun i => Fintype.linearIndependent_iff.mp c.linearIndependent x h₀ i)
    have hp := (h.screen_valid (Ψ (r,y))).positive _ hv
    simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at hp
    refine hp.trans_eq ?_
    simp only [dotProduct,Matrix.mulVec,star_trivial,Matrix.of_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show (h.screen (Ψ (r,y))).gamma (c k) (c i) = (h.screen (Ψ (r,y))).gamma (c i) (c k) from
      h.metric.symm _ _ _]
    ring

theorem area_pos (hr : r ∈ A) (hy : y ∈ W) : 0 < area I g Ψ r y :=
  Real.sqrt_pos.mpr (F.gram_positive hr hy).det_pos

theorem trace_eq (hr : r ∈ A) (hy : y ∈ W) :
    ((gram I g Ψ r y)⁻¹ * second h Ψ r y).trace = h.tau (Ψ (r,y)) := by
  letI := tangent_finite I (Ψ (r,y))
  obtain ⟨c,hc⟩ := F.exists_basis hr hy
  rw [tau,(h.screen_valid _).trace_gram c]
  simp only [hc]
  rfl

/-- `∂_r J = nτJ`. -/
theorem area_transport (hr : r ∈ A) (hy : y ∈ W) :
    HasDerivWithinAt (fun a => area I g Ψ a y)
      (h.n (Ψ (r,y)) * h.tau (Ψ (r,y)) * area I g Ψ r y) A r := by
  have hd := Temporal.density_derivative_within (A := fun a => gram I g Ψ a y)
    (K := second h Ψ r y) (a := -h.n (Ψ (r,y))) hr (F.gram_positive hr hy).det_pos fun i k => by
      convert F.gram_transport hr hy i k using 1
      ring
  rw [neg_neg,F.trace_eq hr hy] at hd
  exact hd

end SectionFlow

end Curvature.Coarea

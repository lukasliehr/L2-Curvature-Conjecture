import Curvature.Measure.Coarea.NullTransport.Area

/-!
# The area equations in transported charts

`sc:coarea:area-transport`, last assertion, and the chart identities of
`sc:coarea:ambient-null-adjoint`(a). A transported chart is a flow of section
charts, so its metric matrix and density satisfy the area equations. A
transported foliation chart restricts to such charts on every level.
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
    {j : ∀ r, P r → M} {h : NullSetting (V := V) I g J t P j u} [IsManifold I ∞ M]

local notation "B" => 𝓘(ℝ,ℝ × Plane)
local notation "D" => 𝓘(ℝ,Plane)
local notation "F" => 𝓘(ℝ,ℝ × (ℝ × Plane))

/-- A chart of the section with a smooth inverse is an immersion into the slab. This is the
hypothesis on `Ψ(r,·)` in `sc:coarea:area-transport`. -/
theorem section_immersion [FiniteDimensional ℝ V] [∀ r, IsManifold 𝓘(ℝ,V) ∞ (P r)] {s : ℝ}
    {r : J} {W : Set Plane} {Ψ : ℝ × Plane → M} (e : PartialEquiv Plane (h.sectionDomain r s))
    (hW : IsOpen W) (he : e.source = W) (ho : IsOpen e.target)
    (hs : letI := (h.embedded r s).charted; ContMDiffOn D D ∞ e.toFun W)
    (hi : letI := (h.embedded r s).charted; ContMDiffOn D D ∞ e.invFun e.target)
    (hΨ : ∀ y ∈ W, Ψ (r.val,y) = h.sectionInclusion r s (e.toFun y)) {y : Plane} (hy : y ∈ W) :
    Function.Injective (mfderiv D I (fun x => Ψ (r.val,x)) y) := by
  letI := (h.embedded r s).charted
  letI := (h.embedded r s).manifold
  have hy' : e.toFun y ∈ e.target := e.map_source' (he ▸ hy)
  have h₁ := (hs.contMDiffAt (hW.mem_nhds hy)).mdifferentiableAt (by simp)
  have h₂ := (hi.contMDiffAt (ho.mem_nhds hy')).mdifferentiableAt (by simp)
  have hE : e.invFun ∘ e.toFun =ᶠ[𝓝 y] id :=
    (hW.eventually_mem hy).mono fun x hx => e.left_inv' (he ▸ hx)
  have hI := hE.mfderiv_eq (I := D) (I' := D)
  rw [mfderiv_comp _ h₂ h₁,mfderiv_id] at hI
  have hg : (fun x => Ψ (r.val,x)) =ᶠ[𝓝 y] h.sectionInclusion r s ∘ e.toFun :=
    (hW.eventually_mem hy).mono hΨ
  have h₃ := (h.section_smooth r s).mdifferentiable (by simp) (e.toFun y)
  rw [hg.mfderiv_eq,mfderiv_comp _ h₃ h₁]
  refine (h.section_injective r s (e.toFun y)).comp ?_
  exact Function.LeftInverse.injective (g := mfderiv D D e.invFun (e.toFun y))
    fun v => DFunLike.congr_fun hI v

namespace TransportedChart

variable {s : ℝ} {J' : Set ℝ} {W : Set Plane} (X : TransportedChart h s J' W) {r : ℝ} {y : Plane}

theorem map_smooth' : ContMDiffOn B I ∞ X.map (J' ×ˢ W) := X.source_eq ▸ X.map_smooth

theorem partial_time (hr : r ∈ J') (hy : y ∈ W) :
    mfderiv 𝓘(ℝ,ℝ) I (fun a => X.map (a,y)) r (1:ℝ) =
      mfderiv B I X.map (r,y) ((1,0) : ℝ × Plane) := by
  have hz : (r,y) ∈ X.source := X.source_eq ▸ ⟨hr,hy⟩
  have hd := (X.map_smooth.contMDiffAt (X.source_open.mem_nhds hz)).mdifferentiableAt (by simp)
  have h₁ : HasMFDerivAt 𝓘(ℝ,ℝ) B (fun a : ℝ => (a,y)) r (ContinuousLinearMap.inl ℝ ℝ Plane) :=
    (hasFDerivAt_prodMk_left r y).hasMFDerivAt
  exact DFunLike.congr_fun (hd.hasMFDerivAt.comp r h₁).mfderiv (1:ℝ)

theorem partial_space (hr : r ∈ J') (hy : y ∈ W) (v : Plane) :
    mfderiv D I (fun x => X.map (r,x)) y v = X.free (r,y) v := by
  have hz : (r,y) ∈ X.source := X.source_eq ▸ ⟨hr,hy⟩
  have hd := (X.map_smooth.contMDiffAt (X.source_open.mem_nhds hz)).mdifferentiableAt (by simp)
  have h₁ : HasMFDerivAt D B (fun x : Plane => (r,x)) y (ContinuousLinearMap.inr ℝ ℝ Plane) :=
    (hasFDerivAt_prodMk_right r y).hasMFDerivAt
  exact DFunLike.congr_fun (hd.hasMFDerivAt.comp y h₁).mfderiv v

/-- A transported chart is a flow of section charts. -/
theorem sectionFlow (hne : J'.Nonempty) : SectionFlow h s J' W X.map where
  optical := X.optical
  interval := X.interval
  proper := by rwa [X.open_time.interior_eq]
  subset := X.subset
  isOpen := X.open_space
  smooth := X.map_smooth'
  time r hr y hy := X.map_time (z := (r,y)) (X.source_eq ▸ ⟨hr,hy⟩)
  label r _ y _ := X.map_label (r,y)
  velocity r hr y hy := by
    rw [X.partial_time (interior_subset hr) hy]
    exact X.velocity _ (X.source_eq ▸ ⟨interior_subset hr,hy⟩)
  immersion r hr y hy := by
    have he : ⇑(mfderiv D I (fun x => X.map (r,x)) y) = X.free (r,y) :=
      funext fun v => X.partial_space hr hy v
    rw [he]
    exact X.free_injective (X.source_eq ▸ ⟨hr,hy⟩)

theorem column_eq (hr : r ∈ J') (hy : y ∈ W) (i : Fin 2) :
    SectionFlow.column I X.map r y i = X.columns (r,y) i := X.partial_space hr hy _

theorem gram_eq (hr : r ∈ J') (hy : y ∈ W) : SectionFlow.gram I g X.map r y = X.gamma (r,y) := by
  ext i k
  rw [X.gamma_apply]
  change g (X.map (r,y)) (SectionFlow.column I X.map r y i) (SectionFlow.column I X.map r y k) = _
  rw [X.column_eq hr hy,X.column_eq hr hy]

/-- `∂_r γ_AB = 2nχ_AB` in a transported chart. -/
theorem gamma_transport (hr : r ∈ J') (hy : y ∈ W) (i k : Fin 2) :
    HasDerivAt (fun a => X.gamma (a,y) i k)
      (2 * h.n (X.map (r,y)) * X.chi (r,y) i k) r := by
  have hd := ((X.sectionFlow ⟨r,hr⟩).gram_transport hr hy i k).hasDerivAt (X.open_time.mem_nhds hr)
  letI := tangent_finite I (X.map (r,y))
  have he : SectionFlow.second h X.map r y i k = X.chi (r,y) i k := by
    change Curvature.Optical.bilinear _ (SectionFlow.column I X.map r y i)
      (SectionFlow.column I X.map r y k) = _
    rw [X.column_eq hr hy,X.column_eq hr hy]
    rfl
  rw [he] at hd
  exact hd.congr_of_eventuallyEq ((X.open_time.eventually_mem hr).mono fun a ha =>
    (congrFun (congrFun (X.gram_eq ha hy) i) k).symm)

/-- `∂_r J = nτJ` in a transported chart. -/
theorem density_transport (hr : r ∈ J') (hy : y ∈ W) :
    HasDerivAt (fun a => X.density (a,y))
      (h.n (X.map (r,y)) * h.tau (X.map (r,y)) * X.density (r,y)) r := by
  have hd := ((X.sectionFlow ⟨r,hr⟩).area_transport hr hy).hasDerivAt (X.open_time.mem_nhds hr)
  have he (a) (ha : a ∈ J') : SectionFlow.area I g X.map a y = X.density (a,y) := by
    rw [SectionFlow.area,X.gram_eq ha hy]
    rfl
  rw [he r hr] at hd
  exact hd.congr_of_eventuallyEq ((X.open_time.eventually_mem hr).mono fun a ha => (he a ha).symm)

end TransportedChart

namespace TransportedFoliation

variable {J' : Set ℝ} {W : Set (ℝ × Plane)} (Φ : TransportedFoliation h J' W) {r s : ℝ} {y : Plane}

/-- `∂_r J = nτJ` in a transported foliation chart. -/
theorem density_transport (hz : (r,(s,y)) ∈ Φ.source) :
    HasDerivAt (fun a => Φ.density (a,(s,y)))
      (h.n (Φ.toFun (r,(s,y))) * h.tau (Φ.toFun (r,(s,y))) * Φ.density (r,(s,y))) r := by
  have hs : (r,y) ∈ J' ×ˢ sliceDomain W s := by rw [Φ.source_eq] at hz; exact hz
  obtain ⟨x,_⟩ := Φ.insert_level s hs
  letI : Nonempty (Sheet u s) := ⟨x⟩
  have hd := (Φ.restrict s).density_transport hs.1 hs.2
  have he : (Φ.restrict s).map (r,y) = Φ.toFun (r,(s,y)) := Φ.restrict_apply s hs
  rw [he,Φ.density_restrict s hs] at hd
  exact hd.congr_of_eventuallyEq ((Φ.open_time.eventually_mem hs.1).mono fun a ha =>
    (Φ.density_restrict s (z := (a,y)) ⟨ha,hs.2⟩).symm)

omit [IsManifold I ∞ M] in
/-- `L = n⁻¹ ∂_r` in a transported foliation chart. -/
theorem generator {z : ℝ × (ℝ × Plane)} (hz : z ∈ Φ.source) :
    h.L (Φ.toFun z) =
      (h.n (Φ.toFun z))⁻¹ • mfderiv F I Φ.toFun z ((1,(0,0)) : ℝ × (ℝ × Plane)) := by
  have hv := Φ.velocity z hz
  exact (smul_smul _ _ _).trans ((congrArg (· • h.L (Φ.toFun z))
    (inv_mul_cancel₀ (h.n_pos (Φ.toFun z)).ne')).trans (one_smul _ _)) |>.symm.trans
      (congrArg ((h.n (Φ.toFun z))⁻¹ • ·) hv.symm)

omit [IsManifold I ∞ M] in
/-- The derivative along `L` in the chart, for a differentiable function. -/
theorem generator_apply {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : M → G}
    (hz : (r,(s,y)) ∈ Φ.source) (hf : MDifferentiableAt I 𝓘(ℝ,G) f (Φ.toFun (r,(s,y)))) :
    mvfderiv I f (Φ.toFun (r,(s,y))) (h.L (Φ.toFun (r,(s,y)))) =
      (h.n (Φ.toFun (r,(s,y))))⁻¹ • deriv (fun a => f (Φ.toFun (a,(s,y)))) r := by
  have hd := (Φ.smooth.contMDiffAt (Φ.source_open.mem_nhds hz)).mdifferentiableAt (by simp)
  have h₁ : HasMFDerivAt 𝓘(ℝ,ℝ) F (fun a : ℝ => (a,(s,y))) r
      (ContinuousLinearMap.inl ℝ ℝ (ℝ × Plane)) := (hasFDerivAt_prodMk_left r (s,y)).hasMFDerivAt
  have h₂ := (hf.hasMFDerivAt.comp r (hd.hasMFDerivAt.comp r h₁))
  let Q : ℝ →L[ℝ] G := (mfderiv I 𝓘(ℝ,G) f (Φ.toFun (r,(s,y)))).comp
    ((mfderiv F I Φ.toFun (r,(s,y))).comp (ContinuousLinearMap.inl ℝ ℝ (ℝ × Plane)))
  have hQ : HasFDerivAt (fun a => f (Φ.toFun (a,(s,y)))) Q r := hasMFDerivAt_iff_hasFDerivAt.mp h₂
  have h₃ : deriv (fun a => f (Φ.toFun (a,(s,y)))) r = mvfderiv I f (Φ.toFun (r,(s,y)))
      (mfderiv F I Φ.toFun (r,(s,y)) ((1,(0,0)) : ℝ × (ℝ × Plane))) := hQ.hasDerivAt.deriv
  rw [Φ.generator hz,map_smul,h₃]

end TransportedFoliation

end Curvature.Coarea

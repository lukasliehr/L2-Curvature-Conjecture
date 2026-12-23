import Curvature.Terminal.Collar.Glue

/-!
# Gluing two labelled spacetimes with the same fields on an open overlap

For `st:fd198-1:attach-collar`, step 2. On `[0,c] × N` use the pullback by `(v,p) ↦ F(v,p)` before
the time `e` and the pullback by `(v,p) ↦ F'(v-s,p)` from `e` on. If the metrics of the leaves and
the lapses agree in the labels for `s < v < e`, both windows `[0,e)` and `(s,c]` carry the
pullback of the corresponding map. The first spacetime is only used before `e`.
-/

open Filter Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 1024

namespace Curvature.Terminal.Collar

open Harmonic (X)
open NormalLapse (leaf)
open ShiftedMetric (dv model timeVector)
open Temporal (Leaf Parametrization Space)

attribute [local instance] Time.Domain.charts Time.Domain.manifold leafCharts leafManifold

local notation "S₃" => 𝓘(ℝ,X)

/-- The closed interval `[0,c]`. -/
def span {c : ℝ} (hc : 0 < c) : Time.Forward where
  carrier := Icc 0 c
  connected := ordConnected_Icc
  proper := ⟨0,left_mem_Icc.mpr hc.le,c,right_mem_Icc.mpr hc.le,hc⟩
  zero := left_mem_Icc.mpr hc.le
  nonneg _ h := h.1
  positive := ⟨c,right_mem_Icc.mpr hc.le,hc⟩

/-- The window `[0,e)`. -/
def lowerWindow {e : ℝ} (he : 0 < e) : Time.Domain where
  carrier := Ico 0 e
  connected := ordConnected_Ico
  proper := ⟨0,⟨le_rfl,he⟩,e/2,⟨(half_pos he).le,half_lt_self he⟩,half_pos he⟩

/-- The window `(s,c]`. -/
def upperWindow {s c : ℝ} (hc : s < c) : Time.Domain where
  carrier := Ioc s c
  connected := ordConnected_Ioc
  proper := ⟨(s+c)/2,⟨by linarith,by linarith⟩,c,⟨hc,le_rfl⟩,by linarith⟩

variable {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] {I : ModelWithCorners ℝ E H}
    {J K : Time.Domain} {g : BilinearField I M} {t : M → ℝ} {F : ℝ × N → M}
    {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    [TopologicalSpace H'] [TopologicalSpace M'] [ChartedSpace H' M'] {I' : ModelWithCorners ℝ E' H'}
    {J' : Time.Domain} {g' : BilinearField I' M'} {t' : M' → ℝ} {F' : ℝ × N → M'}

/-- The pullback by the first map before `e` and by the second one from `e` on. -/
def glued (I : ModelWithCorners ℝ E H) (g : BilinearField I M) (F : ℝ × N → M)
    (I' : ModelWithCorners ℝ E' H') (g' : BilinearField I' M') (F' : ℝ × N → M') (K : Time.Domain)
    (e σ : ℝ) : BilinearField model (K × N) := fun z =>
  if z.1.val < e then inducedField model I (win K F 0) g z
    else inducedField model I' (win K F' σ) g' z

variable [IsManifold S₃ ∞ N] [IsManifold I ∞ M] [IsManifold I' ∞ M'] {σ : ℝ} {z : K × N}

/-- Equal metrics and lapses in the labels give equal pullbacks. -/
theorem pullback_agree (hP : NormalLapse.Product (V := X) I g J t F)
    (hP' : NormalLapse.Product (V := X) I' g' J' t' F')
    (hz : ∀ᶠ w : K × N in 𝓝 z, w.1.val-0 ∈ J.carrier)
    (hz' : ∀ᶠ w : K × N in 𝓝 z, w.1.val-σ ∈ J'.carrier)
    (hm : inducedField S₃ I (leaf F z.1.val) g = inducedField S₃ I' (leaf F' (z.1.val-σ)) g')
    (hl : lapse I g t (F (z.1.val,z.2)) = lapse I' g' t' (F' (z.1.val-σ,z.2))) :
    inducedField model I (win K F 0) g z = inducedField model I' (win K F' σ) g' z := by
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun w => ?_
  have h₁ := win_metric hP hz u.1 w.1 u.2 w.2
  have h₂ := win_metric hP' hz' u.1 w.1 u.2 w.2
  have h₀ : win K F 0 z = F (z.1.val,z.2) := by rw [win,sub_zero]
  rw [h₀,hl,sub_zero,hm] at h₁
  exact h₁.trans h₂.symm

variable [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold S₃ ∞ (Leaf J t s)]
    [∀ s : J', ChartedSpace X (Leaf J' t' s)] [∀ s : J', IsManifold S₃ ∞ (Leaf J' t' s)]
    [T2Space N] [SecondCountableTopology N] [Nonempty N] {s e c : ℝ}

/-- Two labelled spacetimes with the same metrics and lapses in the labels for `s < v < e` have a
common extension on `[0,c]`. Its fields are those of the first spacetime before `e` and those of
the second one after `s`. -/
theorem attach (h₁ : Labelled I g J t F) (h₂ : Labelled I' g' J' t' F') (hs : 0 < s) (hse : s < e)
    (hec : e < c) (hJ : Ico 0 e ⊆ J.carrier) (hJ' : Icc 0 (c-s) ⊆ J'.carrier)
    (hm : ∀ v ∈ Ioo s e, inducedField S₃ I (leaf F v) g = inducedField S₃ I' (leaf F' (v-s)) g')
    (hl : ∀ v ∈ Ioo s e, ∀ x, lapse I g t (F (v,x)) = lapse I' g' t' (F' (v-s,x))) :
    let K : Time.Forward := span (hs.trans (hse.trans hec))
    ∃ (G : BilinearField model (K × N))
      (L : Labelled model G K.toDomain (clock K.toDomain N) (points ⟨0,K.zero⟩)),
      (∀ v ∈ Ico 0 e, L.parametrization.metric v = h₁.parametrization.metric v ∧
        L.parametrization.second L.space v = h₁.parametrization.second h₁.space v) ∧
      ∀ v ∈ Ioc s c, L.parametrization.metric v = h₂.parametrization.metric (v-s) ∧
        L.parametrization.second L.space v = h₂.parametrization.second h₂.space (v-s) := by
  intro K
  let G : BilinearField model (K × N) := glued I g F I' g' F' K.toDomain e s
  let A₁ := lowerWindow (hs.trans hse)
  let A₂ := upperWindow (hse.trans hec)
  have hsub₂ (v) (hv : v ∈ Ioc s c) : v-s ∈ J'.carrier :=
    hJ' ⟨sub_nonneg.mpr hv.1.le,sub_le_sub_right hv.2 s⟩
  have ho₁ : IsOpen {v : K | v.val ∈ A₁.carrier} := by
    have he : {v : K | v.val ∈ A₁.carrier} = {v : K | v.val < e} :=
      Set.ext fun v => ⟨fun h => h.2,fun h => ⟨v.property.1,h⟩⟩
    rw [he]
    exact isOpen_lt continuous_subtype_val continuous_const
  have ho₂ : IsOpen {v : K | v.val ∈ A₂.carrier} := by
    have he : {v : K | v.val ∈ A₂.carrier} = {v : K | s < v.val} :=
      Set.ext fun v => ⟨fun h => h.1,fun h => ⟨h,v.property.2⟩⟩
    rw [he]
    exact isOpen_lt continuous_const continuous_subtype_val
  have W₁ : Window G I g J t F A₁ 0 := by
    refine ⟨h₁.product,fun v hv => ⟨hv.1,(hv.2.trans hec).le⟩,fun v hv => ?_,ho₁,
      fun z hz => if_pos hz.2⟩
    rw [sub_zero]
    exact hJ hv
  have W₂ : Window G I' g' J' t' F' A₂ s := by
    refine ⟨h₂.product,fun v hv => ⟨(hs.trans hv.1).le,hv.2⟩,hsub₂,ho₂,fun z hz => ?_⟩
    by_cases hze : z.1.val < e
    · refine (if_pos hze).trans (pullback_agree h₁.product h₂.product
        (W₁.near (z := z) ⟨z.1.property.1,hze⟩) ?_ (hm _ ⟨hz.1,hze⟩) (hl _ ⟨hz.1,hze⟩ _))
      exact mem_of_superset (continuous_fst.continuousAt.preimage_mem_nhds (ho₂.mem_nhds hz))
        fun w hw => hsub₂ _ hw
    · exact if_neg hze
  have hu : (s+e)/2 ∈ K.carrier := ⟨by linarith,by linarith⟩
  have hu' : (s+e)/2 ∉ K.ends := by
    rw [K.ends_iff]
    rintro (h|h)
    · have h' : (s+e)/2 ≤ 0 := h.2 K.zero
      linarith
    · have h' : c ≤ (s+e)/2 := h.2 (right_mem_Icc.mpr (hs.trans (hse.trans hec)).le)
      linarith
  have L := labelled W₁ W₂ h₁ h₂ hu hu' (fun r hr h => ⟨hr.1,by linarith⟩)
    (fun r hr h => ⟨by linarith,hr.2⟩) (⟨0,K.zero⟩ : K)
  have hn (z : K × N) : normalVelocity model G (clock K.toDomain N) z =
      (timeVector z.1,(0 : TangentSpace S₃ z.2)) :=
    cover_velocity W₁ W₂ (fun v => (lt_or_ge v.val e).imp (fun h => ⟨v.property.1,h⟩)
      fun h => ⟨hse.trans_le h,v.property.2⟩) L.product.metric z
  refine ⟨G,L,fun v hv => ⟨?_,?_⟩,fun v hv => ⟨?_,?_⟩⟩
  · have h := W₁.label_metric L.product.metric L.product.timelike hn ⟨0,K.zero⟩
      h₁.parametrization hv
    rwa [sub_zero] at h
  · have h := W₁.label_second L.product.metric L.product.timelike hn ⟨0,K.zero⟩
      h₁.parametrization h₁.space hv
    rwa [sub_zero] at h
  · exact W₂.label_metric L.product.metric L.product.timelike hn ⟨0,K.zero⟩ h₂.parametrization hv
  · exact W₂.label_second L.product.metric L.product.timelike hn ⟨0,K.zero⟩ h₂.parametrization
      h₂.space hv

end Curvature.Terminal.Collar

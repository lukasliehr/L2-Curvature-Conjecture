import Curvature.Optical.Alignment.Component
import Curvature.Optical.Alignment.Face
import Curvature.Optical.Alignment.SliceLeaf
import Curvature.Optical.Alignment.SliceTrace

/-!
# Traces of the connection arrays on a slab

Lemma `st:fd115-3:connections` for `0 < S ≤ 1`. The leaf chart `Ξ_t(z,y) = Φ_t⁻¹(z,θ(y))` has the
constant `K⁵` and satisfies `Ξ_t(c,y) = X(t,y)`. The slice trace bounds the half norm of every
pulled-back list at every time. The half-order block estimate turns this into `X_∞`.
-/

open Filter MeasureTheory Set Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical.Alignment

open Angular (Space Sphere)
open AngularCutoff.Translated (firstSup radius)
open Bel (ChartPoint ChartSpace)
open Optical.Massive.Arrays (bulkCost)
open Optical.NormalData (Sign)
open Optical.Planar.Bands (realFourier)
open Optical.ShortNull (LeafChart)
open Sharp (Cutoff)
open Sharp.Euclidean (realSize)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K Λ S η : ℝ} {ι : Type*} [Fintype ι]

/-! ### Constants -/

/-- The bound of the volume of the support of the ambient cutoff. -/
def supportVolume (K Λ : ℝ) : ℝ := 32 * Real.pi / 3 * Λ ^ (3/2:ℝ) * radius K Λ 4 ^ 3

/-- The bound of the metric gradient of the ambient cutoff. -/
def ambientSlope (K Λ : ℝ) : ℝ := 4 * √Λ * firstSup / radius K Λ 4

/-- The factor of Hölder's inequality on the support of the ambient cutoff. -/
def localCost (K Λ : ℝ) : ℝ := supportVolume K Λ ^ (1/4:ℝ) * (1 + ambientSlope K Λ) + 1

/-- The constant of the slice norms of the connection arrays. -/
def arrayConstant (K Λ : ℝ) : ℝ :=
  traceCost (Fin 3 × Fin 3) (K^5) * (localCost K Λ * (2*K))

/-- The constant of Lemma `st:fd115-3:connections`. It depends only on `K`, `Λ` and the cutoff
profile. -/
def connectionConstant (K Λ : ℝ) : ℝ := bulkCost (1/2) * arrayConstant K Λ

theorem supportVolume_nonneg (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : 0 ≤ supportVolume K Λ := by
  have hr : 0 < radius K Λ 4 := zero_lt_one.trans_le (AngularCutoff.Translated.one_le_radius hK 4)
  unfold supportVolume
  positivity

theorem ambientSlope_nonneg (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : 0 ≤ ambientSlope K Λ := by
  have hr : 0 < radius K Λ 4 := zero_lt_one.trans_le (AngularCutoff.Translated.one_le_radius hK 4)
  exact div_nonneg (mul_nonneg (by positivity) AngularCutoff.Translated.first_nonneg) hr.le

theorem one_le_localCost (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : 1 ≤ localCost K Λ :=
  le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (supportVolume_nonneg hK hΛ) _)
    (add_nonneg zero_le_one (ambientSlope_nonneg hK hΛ)))

theorem traceCost_nonneg (ι : Type*) [Fintype ι] (hK : 0 ≤ K) : 0 ≤ traceCost ι K := by
  unfold traceCost
  positivity

theorem arrayConstant_nonneg (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) : 0 ≤ arrayConstant K Λ :=
  mul_nonneg (traceCost_nonneg _ (by positivity)) (mul_nonneg
    (zero_le_one.trans (one_le_localCost hK hΛ)) (by positivity))

theorem arrayConstant_le (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) :
    arrayConstant K Λ ≤ connectionConstant K Λ :=
  le_mul_of_one_le_left (arrayConstant_nonneg hK hΛ)
    (Massive.Arrays.one_le_bulkCost (by norm_num))

/-- The bound of the localized list with the norms `A₀` in `L⁴` and `A₁` in `L²`. -/
theorem local_bound (hK : 1 ≤ K) (hΛ : 1 ≤ Λ) (A₀ A₁ : ℝ≥0∞) :
    ENNReal.ofReal (supportVolume K Λ) ^ (1/4:ℝ) * A₀ + (A₁ + ENNReal.ofReal (ambientSlope K Λ) *
      (ENNReal.ofReal (supportVolume K Λ) ^ (1/4:ℝ) * A₀)) ≤
        ENNReal.ofReal (localCost K Λ) * (A₀ + A₁) := by
  have hV := supportVolume_nonneg hK hΛ
  have hG := ambientSlope_nonneg hK hΛ
  have he : ENNReal.ofReal (localCost K Λ) = ENNReal.ofReal (supportVolume K Λ) ^ (1/4:ℝ) *
      (1 + ENNReal.ofReal (ambientSlope K Λ)) + 1 := by
    rw [localCost,ENNReal.ofReal_add (by positivity) zero_le_one,ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add zero_le_one hG,ENNReal.ofReal_one,
      ENNReal.ofReal_rpow_of_nonneg hV (by norm_num)]
  rw [he]
  generalize ENNReal.ofReal (supportVolume K Λ) ^ (1/4:ℝ) = a
  generalize ENNReal.ofReal (ambientSlope K Λ) = g
  calc a * A₀ + (A₁ + g * (a * A₀)) = a * (1 + g) * A₀ + 1 * A₁ := by ring
    _ ≤ (a * (1 + g) + 1) * A₀ + (a * (1 + g) + 1) * A₁ := by gcongr <;> simp
    _ = (a * (1 + g) + 1) * (A₀ + A₁) := by ring

/-! ### Lists -/

/-- A sublist has the smaller Euclidean length. -/
theorem listLength_comp {κ : Type*} [Fintype κ] {e : ι → κ} (he : Function.Injective e)
    (U : κ → Space → ℝ) (x : Space) : listLength (fun i => U (e i)) x ≤ listLength U x := by
  have h : ∑ i, U (e i) x ^ 2 = ∑ k ∈ Finset.univ.map ⟨e,he⟩, U k x ^ 2 :=
    (Finset.sum_map Finset.univ ⟨e,he⟩ fun k => U k x ^ 2).symm
  exact Real.sqrt_le_sqrt (h.trans_le (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) fun _ _ _ => sq_nonneg _))

/-- Bounds of the half norm at every time give the bound of `X_∞`. -/
theorem uniform_traces {F : ℝ × R₂ → EuclideanSpace ℝ ι} {M : ℝ≥0∞} (C : Cutoff)
    (h : ∀ t ∈ Icc 0 S, ∃ hF : MemLp (fun y => F (t,y)) 2 volume,
      realSize (1/2) (hF.toLp _) ≤ M) :
    realFourier C ⊤ S F ≤ ENNReal.ofReal (bulkCost (1/2)) * M := by
  refine Bootstrap.Blocks.uniform C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  obtain ⟨hF,hb⟩ := h t ht
  rwa [Fourier.ProductL2.slice_eq hF]

/-- The bounds `X_∞(F) ≤ M` and `‖F(t)‖_{L²(dy)} ≤ M` at every time of `[0,S]` for a list in the
labels of a face. -/
structure TraceBound (C : Cutoff) (S : ℝ) (F : ℝ × R₂ → EuclideanSpace ℝ ι) (M : ℝ) : Prop where
  block : realFourier C ⊤ S F ≤ ENNReal.ofReal M
  slice : ∀ t ∈ Icc 0 S, MemLp (fun y => F (t,y)) 2 volume ∧
    eLpNorm (fun y => F (t,y)) 2 volume ≤ ENNReal.ofReal M

/-! ### The slab -/

namespace SlabData
variable {p : Heat.Profiles} (D : SlabData p K Λ S η) (σ : Sign) (θ : Sphere) (c : ℝ) {t : ℝ}

/-- The leaf chart `Ξ_t(z,y) = Φ_t⁻¹(z,θ(y))` through the transported graph of level c. -/
def leafChart (ht : t ∈ Icc 0 S) : LeafChart (𝓡 3) (fun x => D.T.slab.slice (t,x))
    (fun x => D.T.v σ (t,x) θ) (K^5) :=
  sliceLeaf (D.labels.graph σ θ t) (D.labels.angular σ θ t) (D.T.slab.riemannian t ht) D.one
    (fun q => (D.chart σ θ).level t ht q) (fun q => (D.labels.angularChart σ θ).level t ht q)
    (fun q u => D.optical σ θ t ht q u) c fun y a => by
      have hb := ((D.planar σ θ c).A.P t).bounds y a
      rw [(D.planar σ θ c).metric t ht y a a] at hb
      exact hb

theorem leafChart_point (ht : t ∈ Icc 0 S) (y : R₂) :
    (D.leafChart σ θ c ht).map (c,y) = D.X σ θ c t y :=
  sliceLeaf_point _ _ _ _ _ _ _ c _ y

/-- The common spatial frame on a slice. -/
def sliceFrame (t : ℝ) (i : Fin 3) (x : Space) : Space := (D.frame (t,x) i.succ).2

theorem sliceFrame_ortho (ht : t ∈ Icc 0 S) (x : Space) (i l : Fin 3) :
    CoordinateDensity.form (d := 3) (fun x => D.T.slab.slice (t,x)) x (D.sliceFrame t i x)
      (D.sliceFrame t l x) = if i = l then 1 else 0 :=
  D.spatial_ortho (Background.mem_slab ht) i l

omit [Fintype ι] in
theorem frameD_slice {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Lapse.slab S))
    (ht : t ∈ Icc 0 S) (I : Fin 3 × ι) (x : Space) :
    frameD (D.sliceFrame t) (fun i x => U i (t,x)) I x = D.toFields.d U I (t,x) := by
  refine (Background.slice_fderiv (hU I.2) (p := (t,x)) ht _).trans ?_
  exact congrArg (fderivWithin ℝ (U I.2) (Lapse.slab S) (t,x))
    (D.frame_succ (Background.mem_slab ht) I.1).symm

theorem sliceNorm_eq (ht : t ∈ Icc 0 S) (q : ℝ≥0∞) (U : ι → ChartPoint → ℝ) :
    sliceNorm D.toFields t q U = eLpNorm (listLength fun i x => U i (t,x)) q
      ((D.T.slab.riemannian t ht).volumeMeasure (EuclideanSpace.basisFun (Fin 3) ℝ)) :=
  congrArg (fun μ => eLpNorm (listLength fun i x => U i (t,x)) q μ) (D.toFramed.leaf_volume ht)

/-- The pull-back of a list of functions on the slab to the graph chart of the face. -/
def pull (U : ι → ChartPoint → ℝ) (z : ℝ × R₂) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => U i (z.1,D.X σ θ c z.1 z.2)

variable {σ θ c} in
/-- The half norm and the norm in `L²(dy)` of a list with bounds in `H¹(Σ_t)`. -/
theorem slab_trace {U : ι → ChartPoint → ℝ} (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Lapse.slab S))
    {A : ℝ≥0∞} (hA : A < ⊤) (ht : t ∈ Icc 0 S)
    (h : sliceNorm D.toFields t 2 U + sliceNorm D.toFields t 2 (D.toFields.d U) ≤ A) :
    ∃ hF : MemLp (fun y => D.pull σ θ c U (t,y)) 2 volume,
      realSize (1/2) (hF.toLp _) ≤ ENNReal.ofReal (traceCost ι (K^5)) * A ∧
      eLpNorm (fun y => D.pull σ θ c U (t,y)) 2 volume ≤
        ENNReal.ofReal (traceCost ι (K^5)) * A := by
  have hd : listLength (frameD (D.sliceFrame t) fun i x => U i (t,x)) =
      listLength fun I x => D.toFields.d U I (t,x) := funext fun x => by
    simp only [listLength,D.frameD_slice hU ht]
  have key := frame_trace (D.leafChart σ θ c ht) (D.sliceFrame_ortho ht)
    (fun i => Lapse.Framed.slice_smooth (hU i) ht) (D.sliceNorm_eq ht 2 U).symm.le
    ((congrArg (fun f => eLpNorm f 2 _) hd).trans (D.sliceNorm_eq ht 2 (D.toFields.d U)).symm).le
    (h.trans_lt hA) c
  simp only [D.leafChart_point σ θ c ht] at key
  obtain ⟨hF,h₁,h₂⟩ := key
  exact ⟨hF,h₁.trans (mul_le_mul_right h _),h₂.trans (mul_le_mul_right h _)⟩

variable {σ θ c} in
/-- The same bounds for a list in `L⁴(Σ_t)` with derivative in `L²(Σ_t)` after multiplication by the
ambient cutoff. -/
theorem slab_local_trace (x₀ : Space) {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Lapse.slab S)) {A : ℝ≥0∞} (hA : A < ⊤) (ht : t ∈ Icc 0 S)
    (h : sliceNorm D.toFields t 4 U + sliceNorm D.toFields t 2 (D.toFields.d U) ≤ A) :
    ∃ hF : MemLp (fun y => D.pull σ θ c (fun i q => D.ambient x₀ q.2 * U i q) (t,y)) 2 volume,
      realSize (1/2) (hF.toLp _) ≤
        ENNReal.ofReal (traceCost ι (K^5)) * (ENNReal.ofReal (localCost K Λ) * A) ∧
      eLpNorm (fun y => D.pull σ θ c (fun i q => D.ambient x₀ q.2 * U i q) (t,y)) 2 volume ≤
        ENNReal.ofReal (traceCost ι (K^5)) * (ENNReal.ofReal (localCost K Λ) * A) := by
  have hd : listLength (frameD (D.sliceFrame t) fun i x => U i (t,x)) =
      listLength fun I x => D.toFields.d U I (t,x) := funext fun x => by
    simp only [listLength,D.frameD_slice hU ht]
  have hc := ((D.transported_face σ θ c).2.2.2.2.2.2 x₀).2
  obtain ⟨hg,hv⟩ := hc.volume t ht
  have hb := (local_bound D.one D.one_ratio (sliceNorm D.toFields t 4 U)
    (sliceNorm D.toFields t 2 (D.toFields.d U))).trans (mul_le_mul_right h _)
  have key := cut_trace (D.leafChart σ θ c ht) (D.sliceFrame_ortho ht)
    (fun i => Lapse.Framed.slice_smooth (hU i) ht) hc.smooth hc.range (hc.gradient t ht) hv
    (D.sliceNorm_eq ht 4 U).symm.le
    ((congrArg (fun f => eLpNorm f 2 _) hd).trans (D.sliceNorm_eq ht 2 (D.toFields.d U)).symm).le
    (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hA)) c
  simp only [D.leafChart_point σ θ c ht] at key
  obtain ⟨hF,h₁,h₂⟩ := key
  exact ⟨hF,h₁.trans (mul_le_mul_right hb _),h₂.trans (mul_le_mul_right hb _)⟩

theorem pull_smooth {U : ι → ChartPoint → ℝ}
    (hU : ∀ i, ContDiffOn ℝ ∞ (U i) (Lapse.slab S)) :
    ContDiffOn ℝ ∞ (D.pull σ θ c U) (Icc 0 S ×ˢ univ) := by
  refine contDiffOn_euclidean.mpr fun i => ?_
  have hX : ContDiffOn ℝ ∞ (fun z : ℝ × R₂ => D.X σ θ c z.1 z.2) (Icc 0 S ×ˢ univ) :=
    (D.chart σ θ).smooth.smooth.comp
      (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)).contDiffOn
      fun _ hz => ⟨hz.1,mem_univ _⟩
  exact (hU i).comp (contDiff_fst.contDiffOn.prodMk hX) fun _ hz => ⟨hz.1,mem_univ _⟩

/-- The row of the spatial connection for one value of the derivative index. -/
theorem spatial_list (ht : t ∈ Icc 0 S) (j : Fin 3) :
    sliceNorm D.toFields t 2 (fun I : Fin 3 × Fin 3 => spatialArray D.toFields (j,I)) +
      sliceNorm D.toFields t 2 (D.toFields.d fun I : Fin 3 × Fin 3 =>
        spatialArray D.toFields (j,I)) ≤ ENNReal.ofReal (2*K*η) := by
  refine le_trans (add_le_add (eLpNorm_mono_real fun x => ?_) (eLpNorm_mono_real fun x => ?_))
    (D.spatial t ht)
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact listLength_comp (Prod.mk_right_injective j)
      (fun I x => spatialArray D.toFields I (t,x)) x
  · rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact listLength_comp (e := fun I : Fin 3 × Fin 3 × Fin 3 => (I.1,(j,I.2)))
      (fun I J h => by simpa [Prod.ext_iff] using h)
      (fun I x => D.toFields.d (spatialArray D.toFields) I (t,x)) x

/-- **Lemma** `st:fd115-3:connections` for `0 < S ≤ 1`. The three spatial arrays and the localized
temporal array, pulled back to the graph chart of the face, have `X_∞` and all slice norms in
`L²(dy)` at most `Cη`. -/
theorem connections (x₀ : Space) (C : Cutoff) :
    (∀ j : Fin 3, TraceBound C S
      (D.pull σ θ c fun I : Fin 3 × Fin 3 => spatialArray D.toFields (j,I))
        (connectionConstant K Λ * η)) ∧
    TraceBound C S (D.pull σ θ c fun I q => D.ambient x₀ q.2 * temporalArray D.toFields I q)
      (connectionConstant K Λ * η) := by
  have hK₀ : 0 ≤ K := zero_le_one.trans D.one
  have hc := zero_le_one.trans (one_le_localCost D.one D.one_ratio)
  have ht₀ := traceCost_nonneg (Fin 3 × Fin 3) (K := K^5) (by positivity)
  have hb₀ : 0 ≤ bulkCost (1/2) :=
    zero_le_one.trans (Massive.Arrays.one_le_bulkCost (by norm_num))
  have hη := D.range.1
  have h₁ : ENNReal.ofReal (traceCost (Fin 3 × Fin 3) (K^5)) * (ENNReal.ofReal (localCost K Λ) *
      ENNReal.ofReal (2*K*η)) = ENNReal.ofReal (arrayConstant K Λ * η) := by
    rw [← ENNReal.ofReal_mul hc,← ENNReal.ofReal_mul ht₀,arrayConstant]
    congr 1
    ring
  have h₂ : ENNReal.ofReal (traceCost (Fin 3 × Fin 3) (K^5)) * ENNReal.ofReal (2*K*η) ≤
      ENNReal.ofReal (arrayConstant K Λ * η) := by
    rw [← h₁]
    refine mul_le_mul_right (le_mul_of_one_le_left bot_le ?_) _
    exact ENNReal.one_le_ofReal.mpr (one_le_localCost D.one D.one_ratio)
  have h₃ : ENNReal.ofReal (bulkCost (1/2)) * ENNReal.ofReal (arrayConstant K Λ * η) =
      ENNReal.ofReal (connectionConstant K Λ * η) := by
    rw [← ENNReal.ofReal_mul hb₀,connectionConstant,mul_assoc]
  have h₄ : ENNReal.ofReal (arrayConstant K Λ * η) ≤
      ENNReal.ofReal (connectionConstant K Λ * η) :=
    ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (arrayConstant_le D.one D.one_ratio) hη)
  refine ⟨fun j => ?_,?_⟩
  · have key (t : ℝ) (ht : t ∈ Icc 0 S) := D.slab_trace (σ := σ) (θ := θ) (c := c)
      (fun I : Fin 3 × Fin 3 => D.conn_smooth j.succ I.1.succ I.2.succ) ENNReal.ofReal_lt_top ht
      (D.spatial_list ht j)
    refine ⟨h₃ ▸ uniform_traces C fun t ht => ?_,fun t ht => ?_⟩
    · obtain ⟨hF,h,-⟩ := key t ht
      exact ⟨hF,h.trans h₂⟩
    · obtain ⟨hF,-,h⟩ := key t ht
      exact ⟨hF,h.trans (h₂.trans h₄)⟩
  · have key (t : ℝ) (ht : t ∈ Icc 0 S) := D.slab_local_trace (σ := σ) (θ := θ) (c := c) x₀
      (fun I : Fin 3 × Fin 3 => D.conn_smooth 0 I.1.succ I.2.succ) ENNReal.ofReal_lt_top ht
      (D.temporal t ht)
    refine ⟨h₃ ▸ uniform_traces C fun t ht => ?_,fun t ht => ?_⟩
    · obtain ⟨hF,h,-⟩ := key t ht
      exact ⟨hF,h.trans h₁.le⟩
    · obtain ⟨hF,-,h⟩ := key t ht
      exact ⟨hF,h.trans (h₁.le.trans h₄)⟩

end SlabData
end Curvature.Optical.Alignment

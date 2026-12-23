import Curvature.ProductSlab.WaveTransfer.Short
import Curvature.Strichartz.FixedFace.Bands
import Curvature.Strichartz.FixedFace.ClassicalPaths

/-!
# The band estimates on the framed product of the wave data

For the second conclusion of `st:fd180-2:core`. Fixed-face wave data give the framed normal product
of `st:fm163-1:bands` with the same lapse, slice metrics, frame and phases. In the labels its
half-waves, their arrays of first and second frame derivatives, the measure `dV` and the mixed norms
are those of `st:a20-fixed-bands:estimates`. A profile of the bands is extended by zero. Hence the
band theorem for both signs is the family of band bounds on the product, with the constant enlarged
to at least one. The bounds pass to every Lebesgue measurable set of times.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ContDiff ENNReal NNReal Manifold Topology Matrix.Norms.L2Operator
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.LowReference.CapBands

open Angular (Space Sphere)
open Angular.Frequency (Sign)
open Harmonic (X)
open Optical.NormalizedPhase.Interval
open ProductSlab (Data chartOf)
open ProductSlab.FixedPhase (Partition Product strip_measurable weighted)
open Restart.Completed (leafVolume)
open Restart.Completed.Annular (waveIntegral_eq)
open Strichartz (Annular Phase mixedNorm mixedNorm_inner partialD partialD_parts radialPower
  secondD spaceNorm spatialD spectralNorm wave)
open Strichartz.FixedFace (BandInputs BandPartition NormalLabels WaveData bandConstant bandPiece
  jointPhase labelTime slabPhase smoothParts_iff strip_parts waveConstant)
open Temporal (Leaf)
open Wave (Point)
open Wave.Normal

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => Optical.NormalizedPhase.Interval.model
local notation "A₄" => 𝓡∂ 4

section Profile

/-- The profile of a partition, extended by zero to all real numbers. -/
def extendProfile (ψ : Partition) (r : ℝ) : ℝ := if r < 1/2 then 0 else ψ.cut r

theorem extendProfile_eq (ψ : Partition) {r : ℝ} (hr : 0 ≤ r) : extendProfile ψ r = ψ.cut r := by
  rw [extendProfile]
  split_ifs with h
  · exact (ψ.support r hr fun hm => hm.1.not_gt h).symm
  · rfl

/-- The extended profile is one of the band theorem. -/
theorem extendProfile_partition (ψ : Partition) : BandPartition (extendProfile ψ) where
  smooth := by
    refine contDiff_iff_contDiffAt.mpr fun r => ?_
    rcases lt_or_ge r (1/2) with h | h
    · exact (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
        ((eventually_lt_nhds h).mono fun s hs => if_pos hs)
    · have hr : 0 < r := by linarith
      exact ((ψ.smooth r hr.le).contDiffAt (Ici_mem_nhds hr)).congr_of_eventuallyEq
        ((eventually_gt_nhds hr).mono fun s hs => extendProfile_eq ψ hs.le)
  nonneg r := by
    rw [extendProfile]
    split_ifs with h
    · exact le_rfl
    · exact (ψ.range r (by linarith)).1
  support := by
    refine closure_minimal (fun r hr => ?_) isClosed_Icc
    by_contra hn
    refine hr ?_
    rw [extendProfile]
    split_ifs with h
    · rfl
    · exact ψ.support r (by linarith) hn
  sum r hr := by
    have he : (fun p : ℤ => extendProfile ψ ((2:ℝ) ^ (-p) * r)) =
        fun p : ℤ => ψ.cut ((2:ℝ) ^ (-p) * r) :=
      funext fun p => extendProfile_eq ψ (mul_pos (zpow_pos two_pos _) hr).le
    rw [he]
    exact ψ.sum r hr

theorem bandPiece_extend (ψ : Partition) (f : Space → ℂ) (p : ℤ) :
    bandPiece (extendProfile ψ) f p = ψ.piece f p := funext fun ξ => by
  rw [bandPiece,extendProfile_eq ψ (mul_nonneg (zpow_pos two_pos _).le (norm_nonneg ξ))]
  rfl

theorem radialPower_weighted (f : Space → ℂ) : radialPower 2 f = weighted f := funext fun ξ => by
  rw [radialPower,weighted,Complex.ofReal_pow]

private theorem factor_le {C K r s : ℝ} {p : ℤ} (hC : C ≤ K) (hs : (p:ℝ) * r = s) (b : ℝ≥0∞) :
    ENNReal.ofReal (C * ((2:ℝ) ^ p) ^ r) * b ≤ ENNReal.ofReal (K * 2 ^ s) * b := by
  rw [← Real.rpow_intCast,← Real.rpow_mul zero_le_two,hs]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg zero_le_two _))) b

end Profile

section Product

variable {S Λ K ε m η : ℝ} {D : Data S} (hW : WaveData D Λ K ε m η)

/-- The framed normal product of the wave data, with the lapse, the slice metrics, the frame and the
two phases of D. -/
def waveProduct : Product S where
  nonneg := D.pos.le
  le_one := D.le_one
  n := hW.cut.whole.n
  g := hW.cut.whole.g
  e := D.legAt
  u := D.phaseAt
  smooth_n := hW.cut.whole.smooth_n
  smooth_g := hW.cut.whole.smooth_g
  smooth_e := D.legAt_smooth
  smooth_u σ := by
    refine ⟨fun _ => ?_,fun h => absurd h D.pos.ne'⟩
    have he : (fun q : (D.J × Space) × Sphere => D.phaseAt σ q.2 (incl q.1)) =
        fun q => D.u σ q.2 q.1 := funext fun q => D.phaseAt_incl σ q.2 q.1
    exact he ▸ hW.joint σ
  lapse_pos hp := hW.cut.whole.n_pos hp
  posDef hp := hW.cut.whole.posDef hp
  orthonormal {p} hp i j :=
    (congrArg (fun L => L (D.legAt i p) (D.legAt j p)) (hW.cut.whole_leaf p)).trans
      (D.legAt_pair i j hp.1)

/-- The product is the one of the short data over the same wave data, for every bound N of
`‖dn‖_{L^∞L³}`. -/
theorem chartOf_product {N : ℝ} (h₀ : 0 ≤ N)
    (hN : hW.chart.cut.whole.slope ≤ ENNReal.ofReal N) :
    (chartOf hW h₀ hN).slab.product = waveProduct hW := rfl

/-- In the labels the half-wave of the product is the parametrix `S_σf`. -/
theorem wave_strip (σ : Sign) (f : Space → ℂ) :
    ((waveProduct hW).wave σ f ∘ incl : D.full.J × Space → ℂ) = wave (jointPhase D σ) f := by
  funext q
  rw [wave,← waveIntegral_eq]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  change (if ξ = 0 then 0 else _ * f ξ) = _
  simp only [jointPhase]
  rw [← D.phaseAt_incl]
  rfl

section Arrays

variable {v : Point 3 → ℂ} (hv : ContDiffOn ℝ ∞ v (strip 0 S))
include hv

/-- The frame derivatives on the slices in the labels. -/
theorem partial_strip (i : Fin 3) : partialD (D.setting D.full) (v ∘ incl) i.succ =
    (waveProduct hW).d i v ∘ incl := by
  funext ⟨r,x⟩
  have hs : DifferentiableAt ℝ (fun y => v ((r:ℝ),y)) x :=
    (ProductSlab.FixedPhase.slice_smooth hv r.2).differentiable (by simp) x
  have hf : D.frameD i v (incl (r,x)) = (waveProduct hW).d i v (incl (r,x)) := D.frameD_slice hs i
  have h := partialD_parts (D.setting D.full)
    ((strip_parts (W := D.full) hv).mdifferentiable (r,x)) i.succ
  have h' := D.d_parts (W := D.full) hv i
  rw [Function.comp_apply,← hf]
  exact Complex.ext (h.1.trans (congrFun h'.1 (r,x))) (h.2.trans (congrFun h'.2 (r,x)))

theorem first_strip : spatialD (D.setting D.full) (v ∘ incl) = (waveProduct hW).grad v ∘ incl :=
  funext fun q => congrArg (WithLp.toLp 2) (funext fun i => congrFun (partial_strip hW hv i) q)

theorem second_strip : secondD (D.setting D.full) (v ∘ incl) = (waveProduct hW).grad₂ v ∘ incl :=
  funext fun q => congrArg (WithLp.toLp 2) (funext fun a => by
    rw [partial_strip hW hv a.2]
    exact congrFun (partial_strip hW ((waveProduct hW).d_smooth hv a.2) a.1) q)

end Arrays

section Measures

/-- The slice measures of the product are the volumes `dμ_t`. -/
theorem product_slice (t : D.full.J) :
    (waveProduct hW).μ t.val = D.μ (D.time D.full t) := by
  rw [← D.volume_form D.full t,← D.leaf_eq D.full t]
  exact congrArg leafVolume (funext fun x => hW.cut.whole_leaf (t.val,x))

theorem product_density (q : D.full.J × Space) :
    (waveProduct hW).ρ (incl q) = D.n D.full q * D.density D.full q := by
  have hd := hW.cut.density_normal q.1.2 q.2
  rw [D.density_form D.full,← D.leaf_eq D.full q.1]
  exact congrArg₂ (· * ·) (D.lapseAt_eq D.full q) hd

/-- The measure of the product is `dV = n dt dμ_t`. -/
theorem product_vol : MeasurePreserving (incl : D.full.J × Space → Point 3) (D.vol D.full)
    (waveProduct hW).vol := by
  have hm := ProductSlab.incl_measurable D.full
  refine ⟨hm.measurable,Measure.ext fun E hE => ?_⟩
  rw [Measure.map_apply hm.measurable hE,D.vol_eq D.full,withDensity_apply _ (hm.measurable hE),
    Product.vol,Product.volumeOn,withDensity_apply _ hE,← Product.slab_measure]
  refine Eq.trans ?_ ((ProductSlab.incl_preserving D.full).setLIntegral_comp_preimage_emb hm
    (fun p => ENNReal.ofReal ((waveProduct hW).ρ p)) E)
  exact setLIntegral_congr_fun (hm.measurable hE) fun q _ =>
    congrArg ENNReal.ofReal (product_density hW q).symm

variable {F : Type*} [NormedAddCommGroup F]

theorem product_total (q : ℝ≥0∞) (Y : Point 3 → F) :
    eLpNorm Y q (waveProduct hW).vol = D.total D.full q (Y ∘ incl) := by
  rw [← (product_vol hW).map_eq,(ProductSlab.incl_measurable D.full).eLpNorm_map_measure]
  rfl

end Measures

end Product

universe w

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M]
    {g : BilinearField A₄ M} {J : Time.Domain} {t : M → ℝ} {S : ℝ}
    {o : DivCurl.TimeOrientation A₄ g} [∀ s : J, ChartedSpace X (Leaf J t s)]
    [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)] {h : Atoms.FramedSlab g J t 0 S o} {D : Data S}
    {Ψ : M ≃ₜ D.full.J × Space} (L : NormalLabels h D.toFramed Ψ) {Λ K ε m η : ℝ}
    (hW : WaveData D Λ K ε m η)
include L

/-- The mixed norms of a function which is continuous in the labels. -/
theorem product_mixed {F : Type*} [NormedAddCommGroup F] {Y : Point 3 → F}
    (hY : Continuous (Y ∘ incl : D.full.J × Space → F)) (q r : ℝ≥0∞) :
    mixedNorm h q r ((Y ∘ incl) ∘ Ψ) = (waveProduct hW).mixed q r Y := by
  letI : MeasurableSpace F := borel F
  haveI : BorelSpace F := ⟨rfl⟩
  have hm : Measurable ((Y ∘ incl) ∘ Ψ) := (hY.comp Ψ.continuous).measurable
  have hJ : J.carrier = Icc 0 S := h.slab.interval
  change eLpNorm _ q (volume.restrict J.carrier) = eLpNorm _ q (volume.restrict (Icc 0 S))
  refine (congrArg (fun I => eLpNorm _ q (volume.restrict I)) hJ).trans ?_
  refine eLpNorm_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  let s' : J := ⟨s,hJ ▸ hs⟩
  refine ((mixedNorm_inner h hm r).2 s').trans ((L.leaf_norm r s' _).trans ?_)
  rw [ProductSlab.Framed.norm,← product_slice hW]
  rfl

/-- The norms of the band theorem are those of the product. -/
theorem band_norms (σ : Sign) {f : Space → ℂ} (hf : Annular f) :
    let v := (waveProduct hW).wave σ f
    let Φ := wave (slabPhase D Ψ σ) f
    spaceNorm h 4 (spatialD h.setting Φ) =
        eLpNorm ((waveProduct hW).grad v) 4 (waveProduct hW).vol ∧
      spaceNorm h 4 (secondD h.setting Φ) =
        eLpNorm ((waveProduct hW).grad₂ v) 4 (waveProduct hW).vol ∧
      mixedNorm h 2 7 (spatialD h.setting Φ) =
        (waveProduct hW).mixed 2 7 ((waveProduct hW).grad v) := by
  intro v Φ
  have hv : ContDiffOn ℝ ∞ v (strip 0 S) := (waveProduct hW).wave_smooth σ hf
  have hp : Strichartz.FixedFace.SmoothParts A (v ∘ incl : D.full.J × Space → ℂ) :=
    strip_parts (W := D.full) hv
  have he : Φ = (v ∘ incl) ∘ Ψ := by
    rw [wave_strip]
    rfl
  have h₁ : spatialD h.setting Φ = ((waveProduct hW).grad v ∘ incl) ∘ Ψ := by
    rw [he,L.spatial_map fun q => hp.mdifferentiable q,first_strip hW hv]
  have h₂ : secondD h.setting Φ = ((waveProduct hW).grad₂ v ∘ incl) ∘ Ψ := by
    rw [he,L.second_map hp,second_strip hW hv]
  have hc : Continuous ((waveProduct hW).grad v ∘ incl : D.full.J × Space → _) :=
    ((waveProduct hW).grad_smooth hv).continuousOn.comp_continuous incl_continuous
      fun q => ⟨q.1.2,mem_univ _⟩
  refine ⟨?_,?_,?_⟩
  · rw [h₁,L.space_norm,product_total]
  · rw [h₂,L.space_norm,product_total]
  · rw [h₁]
    exact product_mixed L hW hc 2 7

/-- **Theorem** `st:a20-fixed-bands:estimates` as the bounds of `st:fm163-1:bands` on the framed
product of the wave data. The constant is `max(1,C)` for the constant C of the band theorem. -/
theorem wave_bands {U : ∀ σ : Sign, Phase A₄ g t σ.val (slabPhase D Ψ σ)} {CI N CH C₄ : ℝ≥0}
    (H : ∀ σ, BandInputs h D Ψ σ (U σ) CI N CH C₄) (ψ : Partition) : (waveProduct hW).Bands ψ
      (max 1 (bandConstant (waveConstant K) η.toNNReal CI N CH C₄)) := by
  have key (σ : Sign) (p : ℤ) (f : Space → ℂ) (hf : MemLp (weighted f) 2 volume) := by
    have hr : MemLp (radialPower 2 f) 2 volume := (radialPower_weighted f).symm ▸ hf
    have hb := (L.band_bounds hW (H σ) (extendProfile_partition ψ) hr p).2.2.2
    obtain ⟨n₁,n₂,n₃⟩ := band_norms L hW σ (ψ.annular (p := p) hf)
    rw [bandPiece_extend,n₁,n₂,n₃,radialPower_weighted] at hb
    exact hb
  have hC := le_max_right 1 (bandConstant (waveConstant K) η.toNNReal CI N CH C₄)
  refine ⟨le_max_left _ _,fun σ p f _ hf hp => ?_,fun σ p f _ hf hp => ?_,
    fun σ p f _ hf hp => ?_,fun σ p f _ hf hp => ?_,fun σ p f _ hf hp => ?_⟩
  · exact ((key σ p f hf).1 hp).1.trans (factor_le hC (by ring) _)
  · exact ((key σ p f hf).1 hp).2.trans (factor_le hC (by ring) _)
  · exact ((key σ p f hf).2 hp).1.trans (factor_le hC (by ring) _)
  · exact ((key σ p f hf).2 hp).2.1.trans (factor_le hC (by ring) _)
  · exact ((key σ p f hf).2 hp).2.2.trans (factor_le hC (by ring) _)

end Curvature.LowReference.CapBands

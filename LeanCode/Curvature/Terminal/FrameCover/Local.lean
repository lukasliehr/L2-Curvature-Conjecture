import Curvature.Coulomb.Data.Rotation
import Curvature.Terminal.FrameCover.Restriction

/-!
# Framed intervals over a window

For the joining part of `st:fd198-2:frame-cover`. The lowered spatial connection entries and the
Coulomb condition are written for spatial fields over a normal product on any time interval. They
depend only on the germs of the metric and of the fields relative to the slab. The rotated frame is
smooth and orthonormal, and the unit normal completes it to a Lorentz basis.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology Matrix.Norms.Frobenius
open scoped Curvature.Coulomb
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Terminal

open Bel (ChartPoint ChartSmooth)
open Chart (Form)
open Connection.Fermi (RotatedFrame)
open Coulomb (Mat₃)
open Harmonic (X)
open Optical
open Optical.Lapse (Framed slab)
open Optical.NormalData (Event)
open Optical.NormalizedPhase.Interval

/-- The product over a closed subinterval. All derivatives are taken within this interval. -/
def narrow {J : Time.Domain} (P : SlabMetric J) {a b : ℝ} (hab : a < b)
    (hs : Icc a b ⊆ J.carrier) : SlabMetric (Time.Domain.closedInterval hab) where
  n := P.n
  h := P.h
  smooth_n := smooth_mono hs P.smooth_n
  smooth_h := smooth_mono hs P.smooth_h
  n_pos hp := P.n_pos ⟨hs hp.1,hp.2⟩
  h_symm hp := P.h_symm ⟨hs hp.1,hp.2⟩
  h_pos hp := P.h_pos ⟨hs hp.1,hp.2⟩

section Definitions

variable {J : Time.Domain} (P : SlabMetric J) (E : Fin 3 → Event → X)

/-- The lowered entry `(A_i)_{jl} = 𝐠(𝐃_{E_i} E_l,E_j)` of spatial fields over a normal product. -/
def spatialEntry (i j l : Fin 3) (z : Event) : ℝ :=
  P.metric z (P.cov (fun w => ((0:ℝ),E l w)) z ((0:ℝ),E i z)) ((0:ℝ),E j z)

/-- The left side `∑ᵢ (∇_{Eᵢ}A)_{jl}(Eᵢ)` of the Coulomb condition. -/
def coulombSum (j l : Fin 3) (z : Event) : ℝ :=
  ∑ i, fderivWithin ℝ (spatialEntry P E i j l) P.slab z ((0:ℝ),E i z) -
    ∑ i, ∑ m, spatialEntry P E i m i z * spatialEntry P E m j l z

/-- A framed interval `[a,b]` of a normal product for spatial fields E which are given only over
this interval: a Fermi frame F with orthonormal initial columns and a skew logarithm φ with
`E = F exp φ` and the norm paths of `st:fm198-2:framed`, where E satisfies the Coulomb condition. -/
structure FramedWindow (a b : ℝ) where
  F : Fin 3 → Event → X
  φ : Event → Mat₃
  rotated : RotatedFrame P a b F φ E
  coulomb : ∀ z ∈ P.slab, ∀ j l, coulombSum P E j l z = 0

end Definitions

namespace FrameCover

/-! ### Germs relative to a slab -/

section Germs

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {f f' : Event → W}
    {s s' U : Set Event} {z : Event}

theorem fderiv_local (hU : IsOpen U) (hs : s' ∩ U = s ∩ U) (hf : EqOn f' f (s ∩ U))
    (hz : z ∈ s ∩ U) : fderivWithin ℝ f' s' z = fderivWithin ℝ f s z := by
  have h₁ : s' =ᶠ[𝓝 z] s := by
    filter_upwards [hU.mem_nhds hz.2] with y hy
    exact propext ⟨fun h => (hs.le ⟨h,hy⟩).1,fun h => (hs.ge ⟨h,hy⟩).1⟩
  rw [fderivWithin_congr_set h₁]
  refine Filter.EventuallyEq.fderivWithin_eq ?_ (hf hz)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz.2)]
    with y hy hy' using hf ⟨hy,hy'⟩

theorem extends_local (hU : IsOpen U) (hs : s' ∩ U = s ∩ U) (hf : EqOn f' f (s ∩ U))
    (h : ChartSmooth s f) (hz : z ∈ s ∩ U) : Coarea.ExtendsAt ∞ s' z f' := by
  obtain ⟨g,D,ho,hD,hg,he⟩ := h z hz.1
  refine ⟨g,D ∩ U,ho.inter hU,⟨hD,hz.2⟩,hg.mono inter_subset_left,fun y hy => ?_⟩
  have hy' : y ∈ s ∩ U := hs.le ⟨hy.1,hy.2.2⟩
  exact (he ⟨hy'.1,hy.2.1⟩).trans (hf hy').symm

end Germs

section Local

variable {J K : Time.Domain} {P : SlabMetric J} {Q : SlabMetric K} {U : Set Event}
    {E E' : Fin 3 → Event → X} (hU : IsOpen U) (hs : Q.slab ∩ U = P.slab ∩ U)
    (hn : EqOn Q.n P.n (P.slab ∩ U)) (hh : EqOn Q.h P.h (P.slab ∩ U))
    (he : ∀ j, EqOn (E' j) (E j) (P.slab ∩ U))
include hU hs hn hh

theorem connection_local : EqOn Q.Γ P.Γ (P.slab ∩ U) := fun z hz => by
  have hm : EqOn Q.metric P.metric (P.slab ∩ U) := fun y hy => by
    rw [SlabMetric.metric,SlabMetric.metric,hn hy,hh hy]
  rw [SlabMetric.Γ,SlabMetric.Γ,hm hz,fderiv_local hU hs hm hz]

include he

theorem entry_local (i j l : Fin 3) :
    EqOn (spatialEntry Q E' i j l) (spatialEntry P E i j l) (P.slab ∩ U) := fun z hz => by
  have hE : EqOn (fun w => ((0:ℝ),E' l w)) (fun w => ((0:ℝ),E l w)) (P.slab ∩ U) :=
    fun y hy => congrArg (Prod.mk 0) (he l hy)
  have hm : Q.metric z = P.metric z := by
    rw [SlabMetric.metric,SlabMetric.metric,hn hz,hh hz]
  rw [spatialEntry,spatialEntry,hm,he i hz,he j hz,SlabMetric.cov,SlabMetric.cov,
    connection_local hU hs hn hh hz,fderiv_local hU hs hE hz,he l hz]

/-- The Coulomb condition is local in time relative to the slab. -/
theorem coulomb_local (j l : Fin 3) {z : Event} (hz : z ∈ P.slab ∩ U) :
    coulombSum Q E' j l z = coulombSum P E j l z := by
  have h := entry_local hU hs hn hh he
  rw [coulombSum,coulombSum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_)
  · rw [fderiv_local hU hs (h i j l) hz,he i hz]
  · rw [h i m i hz,h m j l hz]

end Local

/-- In a framed product the entries are those of the adapted frame. -/
theorem entry_framed {S : ℝ} (B : Framed S) (i j l : Fin 3) :
    EqOn (spatialEntry B.slabMetric (spatialFrame B) i j l) (B.conn i.succ j.succ l.succ)
      (slab S) := fun z hz => by
  have h (j : Fin 3) : EqOn (fun w => ((0:ℝ),spatialFrame B j w)) (B.e j.succ) (slab S) :=
    fun w hw => Prod.ext (B.spatial_time hw j).symm rfl
  rw [B.conn_eq hz]
  change B.metric z ((fderivWithin ℝ (fun w => ((0:ℝ),spatialFrame B l w)) (slab S) z +
    (B.Γ z).flip ((0:ℝ),spatialFrame B l z)) ((0:ℝ),spatialFrame B i z)) _ = _
  rw [fderivWithin_congr (h l) (h l hz)]
  have h' (j : Fin 3) : ((0:ℝ),spatialFrame B j z) = B.e j.succ z := h j hz
  rw [h',h',h']
  rfl

/-- The Coulomb condition of a framed product in terms of its spatial fields. -/
theorem coulomb_framed {S : ℝ} (B : Framed S) : B.Coulomb ↔
    ∀ z ∈ slab S, ∀ j l, coulombSum B.slabMetric (spatialFrame B) j l z = 0 := by
  refine forall₂_congr fun z hz => forall₂_congr fun j l => ?_
  have h := entry_framed B
  have h' (j : Fin 3) : ((0:ℝ),spatialFrame B j z) = B.e j.succ z :=
    Prod.ext (B.spatial_time hz j).symm rfl
  refine Eq.congr_left (Eq.symm ?_)
  rw [coulombSum]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => ?_)
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => ?_)
  · rw [h']
    exact congrArg (fun L : Event →L[ℝ] ℝ => L (B.e i.succ z))
      (fderivWithin_congr (h i j l) (h i j l hz))
  · rw [h i m i hz,h m j l hz]

/-! ### The rotated frame -/

section Rotated

variable {J : Time.Domain} {P : SlabMetric J} {a b : ℝ} {F E : Fin 3 → Event → X}
    {φ : Event → Mat₃} (h : RotatedFrame P a b F φ E)
include h

theorem rotated_smooth (j : Fin 3) : Optical.Slab.Smooth J.carrier (E j) := by
  have hs := Coulomb.slab_comp (Coulomb.slab_pair h.smooth_angle (Coulomb.slab_pi h.smooth_frame))
    (a := fun p : Mat₃ × (Fin 3 → X) => ∑ i, NormedSpace.exp p.1 i j • p.2 i)
    (ContDiff.sum fun i _ =>
      ((Matrix.entryLinearMap ℝ ℝ i j : Mat₃ →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff.comp
      (Elliptic.Gauge.exp_smooth.comp contDiff_fst)).smul
        ((contDiff_apply ℝ X i).comp contDiff_snd))
  intro z hz
  refine (hs z hz).congr ?_
  filter_upwards [self_mem_nhdsWithin] with y hy using (h.rotation y hy j).symm

theorem rotated_orthonormal (hJ : J.carrier = Icc a b) {z : Event} (hz : z ∈ P.slab)
    (j l : Fin 3) : P.h z (E j z) (E l z) = if j = l then 1 else 0 := by
  have ht : z.1 ∈ Icc a b := hJ ▸ hz.1
  have hF := Connection.Fermi.frame_orthonormal P hJ h.smooth_frame h.fermi h.initial ht z.2
  have ho := (Coulomb.mem_rotation₃.mp (Elliptic.Gauge.exp_rotation (h.skew z hz))).1
  have hjl := congrFun (congrFun ho j) l
  rw [Matrix.mul_apply,Matrix.one_apply] at hjl
  rw [h.rotation z hz j,h.rotation z hz l,← hjl]
  simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i,hF,if_pos rfl]
  · rw [Matrix.transpose_apply]
    ring
  · intro k _ hk
    rw [hF,if_neg hk]
    ring
  · exact fun hi => absurd (Finset.mem_univ i) hi

end Rotated

/-- The unit normal and an orthonormal spatial frame form a Lorentz basis. -/
theorem exists_adapted {n : ℝ} (hn : 0 < n) {h : Form X} {E : Fin 3 → X}
    (ho : ∀ i j, h (E i) (E j) = if i = j then 1 else 0) :
    ∃ b : Basis (Fin 4) ℝ ChartPoint, b 0 = (n⁻¹,0) ∧ (∀ j : Fin 3, b j.succ = (0,E j)) ∧
      Observer.LorentzFrame (ClosedData.productForm n h).toBilinForm b 0 := by
  let v : Fin 4 → ChartPoint := Fin.cons (n⁻¹,0) fun j => (0,E j)
  have hv (i j : Fin 4) : ClosedData.productForm n h (v i) (v j) =
      if i = j then (if i = 0 then -1 else 1) else 0 := by
    rw [ClosedData.productForm_apply]
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · have : n ≠ 0 := hn.ne'
      simp only [v,Fin.cons_zero,map_zero,add_zero,if_true]
      field_simp
    · simp [v,(Fin.succ_ne_zero j).symm]
    · simp [v,Fin.succ_ne_zero i]
    · simp [v,ho,Fin.succ_ne_zero i]
  have hi : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have he := congrArg (fun w => ClosedData.productForm n h w (v k)) hc
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,hv,smul_eq_mul,mul_ite,mul_zero,
      Finset.sum_ite_eq',Finset.mem_univ,if_true,map_zero,_root_.zero_apply] at he
    by_cases hk : k = 0
    · simpa [hk] using he
    · simpa [hk] using he
  have hd : Fintype.card (Fin 4) = finrank ℝ ChartPoint := by
    simp [ChartPoint,Bel.ChartSpace,finrank_prod]
  have hb (i : Fin 4) : basisOfLinearIndependentOfCardEqFinrank hi hd i = v i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank hi hd) i
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hi hd,hb 0,fun j => hb j.succ,fun i j => ?_⟩
  rw [hb,hb]
  exact hv i j

end FrameCover
end Curvature.Terminal

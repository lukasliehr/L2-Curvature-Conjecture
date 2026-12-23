import Curvature.Bel.NullCancellation
import Curvature.LowReference.Bilinear.Radial
import Curvature.LowReference.Prefix.CurvaturePoint
import Curvature.Regional.Algebra.Pressure

/-!
# Null cancellation of the Bel tensor in a framed product

For `st:fd180-2:regional`. In a vacuum the contraction `Σ_{i,a} ε_{ial} N_a Q_{ij00}` with a unit
spatial vector N is bounded by `|R| |R(·,·,·,T+N)|`, by the null cancellation lemma
`sc:bel:null-cancellation` at every point of the closed slab. For the unit gradients of the two
phases the vector `T + σN_σ` is the generator L. The entries `Q_{ij00}` are at most `|R|²`.
-/

open Filter Module Set Manifold IsManifold
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Lapse.Framed

open Bel (ChartPoint TFrame entries)
open Connection (sign)
open DivCurl (arrayNorm arrayNorm_nonneg blockNorm blockNorm_eq)
open NormalizedPhase.Interval
open WeylArray (epsilon)

attribute [local instance] Time.Domain.charts Time.Domain.manifold

local notation "A" => NormalizedPhase.Interval.model

theorem entry_le_arrayNorm {ι : Type*} [Fintype ι] (P : ι → ℝ) (i : ι) : |P i| ≤ arrayNorm P :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => P j ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))

theorem jet_value {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [IsManifold I ∞ M] {g : BilinearField I M} {p : M} (hg : SmoothMetric I g)
    (u v w x : TangentSpace I p) :
    letI := tangent_finite I p
    Bel.value (hg.jetTensor 0 p) u v w x = hg.four p u v w x := by
  letI := tangent_finite I p
  rw [Bel.value,SmoothMetric.jetTensor,LinearEquiv.apply_symm_apply]
  rfl

variable {s : ℝ} (B : Framed s) {z : ChartPoint}

section Point

variable (hm : B.Maximal) (q : B.times × Angular.Space)

/-- The frame of the setting is an adapted frame with its own orientation. -/
theorem setting_adapted : TFrame (setting hm).orientation ((setting hm).frame q).orientation
    (_root_.Curvature.normal A B.field (NormalizedPhase.Product.cutClock B.times) q)
      ((setting hm).frame q) :=
  ⟨⟨normal_future_oriented (setting hm).orientation (setting hm).timelike (setting hm).past q,
    normal_unit ((setting hm).timelike q)⟩,(setting hm).first q,(setting hm).orthonormal q,rfl⟩

/-- The curvature entries of the setting are the ones of the product. -/
theorem setting_entries : entries ((setting hm).frame q) ((setting hm).metric.jetTensor 0 q) =
    B.frameCurvature (incl q) := by
  funext i j k l
  refine (Cartan.curvature_entry (setting hm).metric.toSmoothMetric ((setting hm).frame q)
    i j k l).trans ?_
  refine (field_four q _ _ _ _).trans ?_
  have hd (i : Fin 4) : dι q ((setting hm).frame q i) = B.e i (incl q) := dι_e (hm := hm) q i
  change B.four (incl q) (dι q ((setting hm).frame q i)) (dι q ((setting hm).frame q j))
    (dι q ((setting hm).frame q k)) (dι q ((setting hm).frame q l)) = _
  rw [hd,hd,hd,hd]
  rfl

end Point

variable (hv : B.Vacuum) (hm : B.Maximal) (hz : z ∈ slab s)
include hv hm hz

omit hv in
/-- The square of a spatial vector in the frame. -/
theorem spatial_square {N : ChartPoint} (ho : B.metric z (B.T z) N = 0) :
    B.metric z N N = ∑ a : Fin 3, B.metric z N (B.e a.succ z) ^ 2 := by
  let q := B.over z
  have hq : incl q = z := incl_over hz
  let C := setting hm
  let N' : TangentSpace A q := pull q N
  have hN : dι q N' = N := dι_pull q N
  have hg (u v : TangentSpace A q) : B.field q u v = B.metric z (dι q u) (dι q v) := by
    refine (SlabMetric.field_apply u v).trans ?_
    exact congrArg (fun y => B.metric y (dι q u) (dι q v)) hq
  have hd (i : Fin 4) : dι q (C.e i q) = B.e i z := (dι_e (hm := hm) q i).trans (by rw [hq])
  have h := congrArg (B.field q N') (C.decompose q N')
  simp only [map_sum,map_smul,smul_eq_mul,hg,hN,hd] at h
  have h₀ : B.metric z N (B.e 0 z) = 0 := by
    rw [B.metric_symm hz,B.e_zero hz]
    exact ho
  rw [h,Fin.sum_univ_succ,h₀,mul_zero,zero_add]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show sign a.succ = 1 from if_neg (Fin.succ_ne_zero a),one_mul,sq]

/-- The null cancellation for a unit spatial vector N in the labels. -/
theorem bel_null {N : ChartPoint} (ho : B.metric z (B.T z) N = 0) (hu : B.metric z N N = 1)
    (l j : Fin 3) :
    |∑ a : Fin 3, B.metric z N (B.e a.succ z) *
        ∑ i : Fin 3, epsilon i a l * B.belArray z i.succ j.succ 0 0| ≤
      len B.R z * arrayNorm fun a : Fin 4 × Fin 4 × Fin 4 =>
        B.four z (B.e a.1 z) (B.e a.2.1 z) (B.e a.2.2 z) (B.T z + N) := by
  let q := B.over z
  have hq : incl q = z := incl_over hz
  let C := setting hm
  letI := tangent_finite A q
  let b := C.frame q
  let F := C.metric.jetTensor 0 q
  have h := B.setting_adapted hm q
  have he : entries b F = B.frameCurvature z := (B.setting_entries hm q).trans (by rw [hq])
  have hF : Bel.IsWeyl (C.metric.flat q) F :=
    Bel.isWeyl_of_entries (L := C.metric.flat q) (b := b) (C.orthonormal q)
      (he ▸ B.frameCurvature_weyl hv hm hz)
  let N' : TangentSpace A q := pull q N
  have hN : dι q N' = N := dι_pull q N
  have hT : dι q (_root_.Curvature.normal A B.field
      (NormalizedPhase.Product.cutClock B.times) q) = B.T z := by
    rw [B.slabMetric.normal_eq]
    exact congrArg B.T hq
  have hg (u v : TangentSpace A q) : B.field q u v = B.metric z (dι q u) (dι q v) := by
    refine (SlabMetric.field_apply u v).trans ?_
    exact congrArg (fun y => B.metric y (dι q u) (dι q v)) hq
  have hd (i : Fin 4) : dι q (b i) = B.e i z := (dι_e (hm := hm) q i).trans (by rw [hq])
  have hc := (h.null_cancellation C.metric (F := F) (N := N') hF
    (by rw [hg,hN]; exact hu) (by rw [hg,hT,hN]; exact ho)).1
  have hQ : entries b (Bel.Q (C.metric.flat q) b.orientation F) = B.belArray z := by
    rw [Bel.Q_frame (o := b.orientation) (C.orthonormal q),
      Bel.entries_leftDual (C.orthonormal q) rfl,he]
    rfl
  have h₁ : C.metric.observerNorm h.future.2 F = len B.R z := by
    refine (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans (congrArg Real.sqrt ?_)
    refine (h.observer_four C.metric F).trans ?_
    rw [he]
    simp only [WeylArray.lengthSq,Fintype.sum_prod_type]
    rfl
  have h₂ : C.metric.observerNorm h.future.2 (Bel.insertLast F
      (_root_.Curvature.normal A B.field (NormalizedPhase.Product.cutClock B.times) q + N')) =
      arrayNorm fun a : Fin 4 × Fin 4 × Fin 4 =>
        B.four z (B.e a.1 z) (B.e a.2.1 z) (B.e a.2.2 z) (B.T z + N) := by
    refine (Real.sqrt_sq (Real.sqrt_nonneg _)).symm.trans (congrArg Real.sqrt ?_)
    refine (h.observer_three C.metric _).trans ?_
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => congrArg (· ^ 2) ?_
    have hx : b ∘ ![i,j,k] = ![b i,b j,b k] := by funext l; fin_cases l <;> rfl
    rw [Tensor.components_eq_evaluate,← Tensor.covariant_apply,hx,Bel.insertLast_apply]
    refine (jet_value C.metric.toSmoothMetric _ _ _ _).trans ?_
    refine (field_four q _ _ _ _).trans ?_
    rw [hd,hd,hd,map_add,hT,hN,hq]
  rw [h₁,h₂,hQ] at hc
  have hs (a : Fin 3) : Bel.spatialCoords b N' a = B.metric z N (B.e a.succ z) := by
    refine (C.coord q N' a.succ).trans ?_
    rw [show sign a.succ = 1 from if_neg (Fin.succ_ne_zero a),one_mul]
    refine (hg _ _).trans ?_
    rw [hN]
    exact congrArg (B.metric z N) (hd a.succ)
  have e : (∑ a : Fin 3, B.metric z N (B.e a.succ z) *
      ∑ i : Fin 3, epsilon i a l * B.belArray z i.succ j.succ 0 0) =
      Bel.NullCancellation.transverse (B.belArray z) (Bel.spatialCoords b N') l j := by
    rw [Bel.NullCancellation.transverse,Matrix.of_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs]
    ring
  rw [e]
  exact (entry_le_arrayNorm (fun p : Fin 3 × Fin 3 =>
    Bel.NullCancellation.transverse (B.belArray z) (Bel.spatialCoords b N') p.1 p.2) (l,j)).trans
      ((blockNorm_eq _).symm.trans_le hc)

/-- The pressure block `Q_{ij00}` is at most `|R|²`. -/
theorem bel_pressure : arrayNorm (fun a : Fin 3 × Fin 3 => B.belArray z a.1.succ a.2.succ 0 0) ≤
    len B.R z ^ 2 := by
  let q := B.over z
  have hq : incl q = z := incl_over hz
  let C := setting hm
  letI := tangent_finite A q
  let b := C.frame q
  let F := C.metric.jetTensor 0 q
  have he : entries b F = B.frameCurvature z := (B.setting_entries hm q).trans (by rw [hq])
  have hw := B.frameCurvature_weyl hv hm hz
  have hF : Bel.IsWeyl (C.metric.flat q) F :=
    Bel.isWeyl_of_entries (L := C.metric.flat q) (b := b) (C.orthonormal q) (he ▸ hw)
  have hQ : entries b (Bel.Q (C.metric.flat q) b.orientation F) = B.belArray z := by
    rw [Bel.Q_frame (o := b.orientation) (C.orthonormal q),
      Bel.entries_leftDual (C.orthonormal q) rfl,he]
    rfl
  have hp : Bel.PairInvariant (B.belArray z) :=
    hQ ▸ Bel.Q_pairs_frame hF (C.orthonormal q) b.orientation
  have h := (Regional.pressure_bound hp fun i j => ((Bel.quadratic_components hw).2.2 i j).1).2
  have h₀ : B.belArray z 0 0 0 0 = 1/8 * len B.R z ^ 2 := by
    rw [B.belArray_energy hv hm hz,len,DivCurl.arrayNorm_sq]
  rw [← (Bel.quadratic_components hw).1,blockNorm_eq] at h
  change _ ≤ (√3 + 2) * B.belArray z 0 0 0 0 at h
  refine h.trans ?_
  rw [h₀]
  have h₃ : √3 ≤ 2 := Real.sqrt_le_iff.mpr (by norm_num)
  nlinarith only [h₃,sq_nonneg (len B.R z)]

end Curvature.Optical.Lapse.Framed

namespace Curvature.Strategy.Provisional.PhasePair

open Angular (Sphere)
open Bel (ChartPoint)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Optical.Lapse (Framed slab)
open Optical.Lapse.Framed (len len_nonneg)
open Optical.NormalData (Sign)
open WeylArray (epsilon)

variable {S : ℝ} {B : Framed S} (Q : PhasePair B) (σ : Sign) (θ : Sphere) {z : ChartPoint}

/-- The spatial vector `σN_σ` is a unit vector orthogonal to T, with the components `σ(N_σ)_a`. -/
theorem unit_vector (hz : z ∈ slab S) : B.metric z (B.T z) (0,Q.N σ θ z) = 0 ∧
    B.metric z (0,Q.N σ θ z) (0,Q.N σ θ z) = 1 ∧
    ∀ a : Fin 3, B.metric z (0,Q.N σ θ z) (B.e a.succ z) = σ.val * Q.unitEntry σ θ a z := by
  have hσ : σ.val * σ.val = 1 := Dispersive.Rays.TransportedDatum.sign_sq σ
  have hs := Q.slope_pos σ θ hz
  have hg : B.g z (Q.grad σ θ z) (Q.grad σ θ z) = Q.slope σ θ z ^ 2 :=
    (Real.sq_sqrt (B.nonneg hz _)).symm
  refine ⟨?_,?_,fun a => ?_⟩
  · rw [B.normal]
    simp only [mul_zero]
  · rw [B.metric_apply]
    simp only [mul_zero,zero_add,N,map_smul,smul_apply,smul_eq_mul,hg]
    field_simp
    linear_combination hσ
  · rw [B.metric_apply]
    simp only [mul_zero,zero_mul,zero_add,N,map_smul,smul_apply,smul_eq_mul]
    have h := space_pair B hz (Q.phase_diff σ θ hz) (B.e a.succ z).2
    change B.g z (Q.grad σ θ z) (B.e a.succ z).2 = _ at h
    have he : B.e a.succ z = (0,(B.e a.succ z).2) := B.e_succ hz a
    rw [h,unitEntry,Framed.ds]
    conv_rhs => rw [he]
    ring

/-- The unit gradient has length one. -/
theorem unitEntry_square (hm : B.Maximal) (hz : z ∈ slab S) :
    ∑ a, Q.unitEntry σ θ a z ^ 2 = 1 := by
  obtain ⟨h₁,h₂,h₃⟩ := Q.unit_vector σ θ hz
  have hσ : σ.val * σ.val = 1 := Dispersive.Rays.TransportedDatum.sign_sq σ
  rw [← h₂,B.spatial_square hm hz h₁]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h₃]
  linear_combination -(Q.unitEntry σ θ a z ^ 2) * hσ

/-- The null cancellation on the levels of a phase. -/
theorem bel_unit (hv : B.Vacuum) (hm : B.Maximal) (hz : z ∈ slab S) (l j : Fin 3) :
    |∑ a : Fin 3, Q.unitEntry σ θ a z *
        ∑ i : Fin 3, epsilon i a l * B.belArray z i.succ j.succ 0 0| ≤
      len B.R z * arrayNorm (Q.RL σ θ z) := by
  obtain ⟨h₁,h₂,h₃⟩ := Q.unit_vector σ θ hz
  have h := B.bel_null hv hm hz h₁ h₂ l j
  refine le_trans (le_of_eq ?_) h
  simp only [h₃,mul_assoc,← Finset.mul_sum]
  rw [abs_mul,Dispersive.Rays.TransportedDatum.sign_abs,one_mul]

end Curvature.Strategy.Provisional.PhasePair

import Curvature.Strategy.FaceRecords.Caps
import Curvature.Strategy.Provisional.GraphLabels
import Curvature.Optical.SignedFaces.OpticalTraces

/-!
# Fixed optical and Hessian traces of the face records

`st:fd152-4:traces`. Face records together with a primitive of `nρ` in the graph labels give the
two inputs of the fixed optical traces, namely the first energies and the curvature data of every
signed face. The connection bound is (B3) of the provisional data.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.NormalFoliation Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

attribute [local instance] Curvature.Time.Domain.charts Curvature.Time.Domain.manifold
attribute [local instance] Curvature.Optical.ReferenceCut.leafCharts
  Curvature.Optical.ReferenceCut.leafManifold

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Heat.Plane (X)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.FixedFace.Traces (Primitive)
open Optical.Lapse (Framed UniformProduct slab)
open Optical.NormalData (Event Sign)
open Optical.NormalizedPhase.Product (cutClock cut_clock)

variable {S d : ℝ} {c : Extension.Classical.Choices} {A₁ : Extension.Classical.Setup c}
    {p : Parameters A₁} {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold}
    {z : Sizes}

/-! ### The connection bound -/

private theorem sum_embed {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {e : α → β}
    (he : Function.Injective e) (f : β → ℝ) : ∑ a, f (e a) ^ 2 ≤ ∑ b, f b ^ 2 := by
  rw [← Finset.sum_image (s := Finset.univ) (g := e) (f := fun b => f b ^ 2) he.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg fun b => sq_nonneg _

private def place (a : Fin 3 × Fin 3 × Fin 3) : Fin 3 × Fin 4 × Fin 4 :=
  (a.1,a.2.2.succ,a.2.1.succ)

private theorem place_injective : Function.Injective place := by
  rintro ⟨i,j,l⟩ ⟨i',j',l'⟩ h
  simp only [place,Prod.mk.injEq,Fin.succ_inj] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

/-- **The connection of the leaves.** On every leaf the coefficients Γ and their frame derivatives
in `L²` are bounded by `√2 η`, by (B3). -/
theorem Inputs.connection_bound (I : Inputs P D hs S d z) {Λ : ℝ} (hc : Compared I.toFramed Λ) :
    (I.uniform hc).ConnectionBound (√2 * z.η) := by
  intro t ht
  let U := I.uniform hc
  let B := I.toFramed
  have h₁ : U.leafNorm t 2 U.gamma ≤ B.leafNorm t 2 B.spatial := by
    refine eLpNorm_mono_real fun x => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun a _ => le_of_eq ?_).trans
      (sum_embed place_injective fun i => B.spatial i (t,x)))
    exact congrArg (· ^ 2) (U.gamma_eq a (z := (t,x)) ⟨ht,mem_univ x⟩)
  have h₂ : U.leafNorm t 2 (U.d U.gamma) ≤ B.leafNorm t 2 (B.d B.spatial) := by
    refine eLpNorm_mono_real fun x => ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hi : Function.Injective fun a : Fin 3 × Fin 3 × Fin 3 × Fin 3 => (a.1,place a.2) :=
      Function.injective_id.prodMap place_injective
    refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun a _ => le_of_eq ?_).trans
      (sum_embed hi fun i => B.d B.spatial i (t,x)))
    have hz : (t,x) ∈ slab S := ⟨ht,mem_univ x⟩
    exact congrArg (fun L : Bel.ChartPoint →L[ℝ] ℝ => (L (B.e a.1.succ (t,x))) ^ 2)
      (fderivWithin_congr (fun y hy => U.gamma_eq a.2 hy) (U.gamma_eq a.2 hz))
  have h₃ := B.leafNorm_factor (Real.sqrt_nonneg 2) ht (p := 2) fun z hz => B.spatial_len hz
  have h₄ := B.leafNorm_factor (Real.sqrt_nonneg 2) ht (p := 2) fun z hz => B.d_spatial_len hz
  have h₅ := B.leaf_bound (fun i => (B.pairs_smooth i).continuousOn) (p := 2) (by norm_num) ht
  have h₆ := B.leaf_bound (fun i => (B.d_smooth B.pairs_smooth i).continuousOn) (p := 2)
    (by norm_num) ht
  have h₂' : ENNReal.ofReal 2 = 2 := by norm_num
  rw [h₂'] at h₅ h₆
  have h₇ := I.normalData.spatial
  refine (add_le_add (h₁.trans h₃.le) (h₂.trans h₄.le)).trans ?_
  rw [← mul_add,ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
  exact mul_le_mul_right (((add_le_add h₅ h₆).trans h₇).trans (ENNReal.ofReal_le_ofReal z.m_le)) _

/-! ### The two inputs of the fixed optical traces -/

namespace FaceRecords

variable {k : RecordConstants} {I : Inputs P D hs S d z} (F : FaceRecords k I)

/-- The signed faces of the records in the original angular labels. -/
def signedFaces : SignedFaces (I.uniform F.normal.comparison) :=
  F.angular.signedFaces F.normal.comparison

/-- The source `nρ` on a transported graph, in the coordinates `y` of its labels. -/
def source (σ : Sign) (θ : Sphere) (v : ℝ) (y : ℝ × X) : ℝ :=
  F.signedFaces.source σ θ ((F.labels.graphChart σ θ).point v y)

include F in
/-- The size `max(32m,η)` of the lapse data lies in `[0,1]`. -/
theorem size_mem : max (32 * z.m) z.η ∈ Icc (0:ℝ) 1 :=
  ⟨z.η_mem.1.le.trans (le_max_right _ _),max_le F.unit z.unit⟩

theorem size_le (z : Sizes) : (1 + 2 * √2) * z.m ≤ max (32 * z.m) z.η :=
  (mul_le_mul_of_nonneg_right array_factor z.m_mem.1.le).trans (le_max_left _ _)

/-- The fixed charts of the graph labels at one level. -/
theorem graph_link (σ : Sign) (θ : Sphere) (v : ℝ) :
    I.FaceLink F.normal.comparison F.size_mem (size_le z) (F.labels.graphChart σ θ)
      (I.graphCharts F.normal.comparison F.size_mem (size_le z) F.threshold F.comparison
        le_rfl σ θ) v :=
  I.graph_link F.normal.comparison F.size_mem (size_le z) F.threshold F.comparison le_rfl σ θ v

/-- **The first energies.** With `B ≥ C_o`, `B ≥ C` and `Bη ≤ 1` they are bounded by `Bη`. -/
theorem firstEnergies {B : ℝ} (h₁ : k.ordinary ≤ B) (h₂ : k.initial ≤ B) (hB : B * z.η ≤ 1)
    (σ : Sign) (θ : Sphere) (v : ℝ) : F.signedFaces.FirstEnergies σ θ v (B * z.η) := by
  have hη := z.η_mem.1.le
  have hC := F.comparison.graph σ θ
  have hB₀ : 0 ≤ B := zero_le_one.trans (k.one_ordinary.trans h₁)
  refine ⟨⟨mul_nonneg hB₀ hη,hB⟩,?_,?_⟩
  · refine (F.angular.first_energies F.normal.comparison k.one_chart hC
      (F.graph_link σ θ v)).trans_le ?_
    exact (F.ordinary.energies σ θ v).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h₁ hη))
  · refine le_trans (le_self_add.trans (F.angular.cap_incoming F.normal.comparison
      (F.graph_link σ θ v) k.one_chart hC F.caps)) (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul h₂ I.input F.caps.nonneg hB₀

/-- **The curvature data.** The primitive on the transported graph gives the curvature data of the
signed face in the chart of the graph labels. -/
theorem curvatureData {B K C : ℝ} (hC : 1 ≤ C) (h₁ : k.chart ≤ K) (h₂ : C ≤ K)
    (h₃ : k.initial ≤ B) (hB : B * z.η ≤ 1) (σ : Sign) (θ : Sphere) (v : ℝ)
    (Q : Primitive S (F.source σ θ v)) (hQ : Q.size ≤ ENNReal.ofReal (C * z.η)) :
    Nonempty (F.signedFaces.CurvatureData σ θ v K (B * z.η)) := by
  have hη := z.η_mem.1.le
  have hB₁ : 1 ≤ B := k.one_initial.trans h₃
  have hK : 1 ≤ K := hC.trans h₂
  have hc : (F.labels.graphChart σ θ).Comparison K :=
    FaceChart.Comparison.mono (F.comparison.graph σ θ) (zero_lt_one.trans_le k.one_chart) h₁
  refine ⟨⟨⟨mul_nonneg (zero_le_one.trans hB₁) hη,hB⟩,?_,
    F.angular.signedChart F.normal.comparison (F.labels.graphChart σ θ) hK hc v,Q,?_⟩⟩
  · refine le_trans (le_add_self.trans (F.angular.cap_incoming F.normal.comparison
      (F.graph_link σ θ v) hK hc F.caps)) (ENNReal.ofReal_le_ofReal ?_)
    refine (mul_le_mul h₃ I.input F.caps.nonneg (zero_le_one.trans hB₁)).trans ?_
    exact le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hB₁) hη) hK
  · refine hQ.trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul h₂ (le_mul_of_one_le_left hη hB₁) hη (zero_le_one.trans hK)

end FaceRecords

/-- **Lemma** `st:fd152-4:traces`. The trace constant `C_tr` is universal, and `a`, `C` and `C₁`
depend only on the constants of the face records and on `C_s`. For face records with `η ≤ a` and a
primitive of `nρ` on every transported graph, whose four norms sum to at most `C_s η`, all
conclusions of the fixed optical traces hold for the signed faces in the original angular labels,
with linear bounds of right side `Cη`. On every restriction to `[r,s]` these are the bounds and the
trace predicates of the frame Hessian `H_ik = e_i(e_k u_σ)`, on the prefix `[0,s]` with births in
`[0,r]` they are the predicates of the signed pair, and on a singleton they are the section
bounds. -/
theorem face_traces : ∃ Ctr : ℝ, 1 ≤ Ctr ∧ ∀ (k : RecordConstants) {Cs : ℝ}, 1 ≤ Cs →
    ∃ a C C₁ : ℝ, 0 < a ∧ 0 < C ∧ 1 ≤ C₁ ∧
      ∀ {c : Extension.Classical.Choices} {A₁ : Extension.Classical.Setup c} {p : Parameters A₁}
        {P : Choices p} {D : CutoffInput p} {hs : D.d.η.toReal ≤ P.threshold} {S d : ℝ}
        {z : Sizes} {I : Inputs P D hs S d z} (F : FaceRecords k I), z.η ≤ a →
        (∀ (σ : Sign) (θ : Sphere) (v : ℝ), ∃ Q : Primitive S (F.source σ θ v),
          Q.size ≤ ENNReal.ofReal (Cs * z.η)) →
        F.signedFaces.OpticalBounds (C * z.η) ∧
        (∀ {r s : ℝ} (h₀ : 0 ≤ r) (hrs : r < s) (hs : s ≤ S),
          F.signedFaces.RestrictedBounds hrs (Icc_subset_Icc h₀ hs) (C * z.η) ∧
          F.signedFaces.RestrictedConditions hrs (Icc_subset_Icc h₀ hs) C₁ Ctr ∧
          let U := I.uniform F.normal.comparison
          let K := Time.Domain.closedInterval (h₀.trans_lt hrs)
          let hK : K.carrier ⊆ U.times.carrier := Icc_subset_Icc le_rfl hs
          let B := U.cutting (h₀.trans_lt hrs) hK
          letI := B.charts
          letI := B.manifold
          letI := TimeCut.leafCharts (t := cutClock U.times) (K := K) (J := U.times) hK
          letI := TimeCut.leafManifold (t := cutClock U.times) (K := K) (J := U.times) hK
          (F.signedFaces.prefixPair (h₀.trans_lt hrs) hK ⟨h₀,hrs.le⟩).Bounds C₁) ∧
        ∀ t ∈ Icc 0 S, F.signedFaces.SingletonBounds t (C * z.η) := by
  obtain ⟨Ctr,h₁,key⟩ := SignedFaces.optical_traces
  refine ⟨Ctr,h₁,fun k Cs hCs => ?_⟩
  let K := max k.chart Cs
  let B := max 2 (max k.ordinary k.initial)
  have hK : 1 ≤ K := hCs.trans (le_max_right _ _)
  have hB₂ : 2 ≤ B := le_max_left _ _
  have hB : 0 < B := zero_lt_two.trans_le hB₂
  have ho : k.ordinary ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hi : k.initial ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C,C₁,hC,hC₁,H⟩ := key K hK
  refine ⟨B⁻¹,2*C*B,C₁,inv_pos.mpr hB,by positivity,hC₁,?_⟩
  intro c A₁ p P D hs S d z I F hη hQ
  have h₀ : 0 ≤ z.η := z.η_mem.1.le
  have h₂ : B * z.η ≤ 1 :=
    (mul_le_mul_of_nonneg_left hη hB.le).trans_eq (mul_inv_cancel₀ hB.ne')
  have hm : B * z.η ∈ Icc (0:ℝ) 1 := ⟨mul_nonneg hB.le h₀,h₂⟩
  have hs₂ : √2 ≤ B := le_trans (Real.sqrt_le_sqrt (by norm_num : (2:ℝ) ≤ 2^2) |>.trans_eq
    (Real.sqrt_sq zero_le_two)) hB₂
  have hΓ : (I.uniform F.normal.comparison).ConnectionBound (B * z.η) := fun t ht =>
    (I.connection_bound F.normal.comparison t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hs₂ h₀))
  have h := H F.signedFaces hm hm hΓ (F.firstEnergies ho hi h₂) fun σ θ v => by
    obtain ⟨Q,h₃⟩ := hQ σ θ v
    exact F.curvatureData hCs (le_max_left _ _) (le_max_right _ _) hi h₂ σ θ v Q h₃
  have e : C * (B * z.η + B * z.η) = 2*C*B * z.η := by ring
  rw [e] at h
  exact ⟨h.1,h.2.1,h.2.2.1⟩

end Curvature.Strategy.Provisional

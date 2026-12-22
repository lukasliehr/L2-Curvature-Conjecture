import Curvature.Optical.Cylinder.Twisted.Identities

/-!
# Projected curl, trace and bundle curvature

For `st:first-optical:twisted` combine the exact rows. The ordered
square sums use the orthonormal cylinder frame and its image in the
slice, up to both caps.
-/

open Filter Set Manifold IsManifold Module
open scoped ContDiff Topology Manifold
noncomputable section
namespace Curvature.Optical.Cylinder.Data
open Transported Coarea
open Sharp (X)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]
    {g : BilinearField I M} {t u : M → ℝ} {s u₀ : ℝ}
    (A : Data I g t u s u₀) {z : Base} (C : Connection.Setting I g t)

local notation "D" => domain s
local notation "∇" => A.metric.vectorDerivative

set_option backward.isDefEq.respectTransparency false

def lengthSq (z : Base) (Y : TangentSpace I (A.Φ z)) := g (A.Φ z) Y Y

/-- The square sums of the ordered entries. -/
def curlSize (z : Base) := √(∑ i, ∑ j, A.lengthSq z (A.curl z i j))
def traceSize (z : Base) := √(A.lengthSq z (A.trace z))
def bundleCurvature (z : Base) (i j l : Fin 3) :=
  A.curvatureE (A.spatialFrame l) z (A.frame z i) (A.frame z j)
def curvatureSize (z : Base) := √(∑ i, ∑ j, ∑ l, A.lengthSq z (A.bundleCurvature z i j l))

theorem spatial_sum (hz : z ∈ D) {Y : TangentSpace I (A.Φ z)}
    (hY : g (A.Φ z) (A.T (A.Φ z)) Y = 0) :
    Y = ∑ i, g (A.Φ z) Y (A.spatialFrame i z) • A.spatialFrame i z := by
  obtain ⟨v,rfl⟩ := A.identify_onto hz Y hY
  have hv := (A.frameBasis hz).sum_repr v
  have hh : A.identify z v = ∑ i, (A.frameBasis hz).repr v i • A.spatialFrame i z := by
    change A.identifyL z v = _
    conv_lhs => rw [← hv]
    simp only [map_sum,map_smul,A.frameBasis_apply hz]
    rfl
  have hc (i) : g (A.Φ z) (A.identify z v) (A.spatialFrame i z) = (A.frameBasis hz).repr v i := by
    rw [hh]
    simp only [map_sum,map_smul,sum_apply,smul_apply,smul_eq_mul,A.spatialFrame_ortho hz,mul_ite,
      mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp only [hc]
  exact hh

theorem square_sum (hz : z ∈ D) {Y : TangentSpace I (A.Φ z)}
    (hY : g (A.Φ z) (A.T (A.Φ z)) Y = 0) :
    A.lengthSq z Y = ∑ i, g (A.Φ z) Y (A.spatialFrame i z) ^ 2 := by
  have h : g (A.Φ z) Y Y =
      g (A.Φ z) Y (∑ i, g (A.Φ z) Y (A.spatialFrame i z) • A.spatialFrame i z) :=
    congrArg (g (A.Φ z) Y) (A.spatial_sum hz hY)
  rw [lengthSq,h]
  simp only [map_sum,map_smul,smul_eq_mul,sq]

theorem square_bound (hz : z ∈ D) {Y : TangentSpace I (A.Φ z)}
    (hY : g (A.Φ z) (A.T (A.Φ z)) Y = 0) {c : ℝ}
    (h : ∀ i, |g (A.Φ z) Y (A.spatialFrame i z)| ≤ c) : A.lengthSq z Y ≤ 3 * c ^ 2 := by
  rw [A.square_sum hz hY]
  calc
    _ ≤ ∑ _i : Fin 3, c ^ 2 := Finset.sum_le_sum fun i _ => sq_le_sq' (abs_le.mp (h i)).1
      (abs_le.mp (h i)).2
    _ = _ := by simp

theorem P_spatial (z : Base) (i j : Fin 3) :
    g (A.Φ z) (A.T (A.Φ z)) (A.P z i j) = 0 := by
  rw [P,endDerivative,map_sub,A.nablaE_spatial,sliceForm,map_neg,A.normal_spatial]
  simp

theorem curl_spatial (z : Base) (i j : Fin 3) :
    g (A.Φ z) (A.T (A.Φ z)) (A.curl z i j) = 0 := by
  rw [curl,map_sub,A.P_spatial z,A.P_spatial z,sub_zero]

theorem trace_spatial (z : Base) : g (A.Φ z) (A.T (A.Φ z)) (A.trace z) = 0 := by
  rw [trace,map_sum]
  exact Finset.sum_eq_zero fun i _ => A.P_spatial z i i

theorem bundleCurvature_spatial (z : Base) (i j l : Fin 3) :
    g (A.Φ z) (A.T (A.Φ z)) (A.bundleCurvature z i j l) = 0 := by
  rw [bundleCurvature,curvatureE,map_sub,A.nablaE_spatial,A.nablaE_spatial,sub_zero]

private def slot : Fin 3 → Slot := ![3,1,2]

private theorem slot_eq (z : Base) (i : Fin 3) : A.spatialFrame i z = A.nullTuple z (slot i) := by
  fin_cases i <;> rfl

/-- The source of the projected curl and trace. -/
def curlSource (z : Base) :=
  8 * A.goodRows z + C.normSqK (A.Φ z) + 2 * C.hessianSize (A.Φ z)

theorem curlSource_nonneg (z : Base) : 0 ≤ A.curlSource C z := by
  have h := A.goodRows_nonneg z
  unfold curlSource Connection.Setting.normSqK Connection.Setting.hessianSize
  positivity

private theorem source_entry (hn : 1/2 ≤ lapse I g t (A.Φ z)) (hz : z ∈ D)
    (i l : Fin 3) :
    |C.source (A.Φ z) (A.spatialFrame i z) (A.spatialFrame l z)| ≤
      C.normSqK (A.Φ z) + 2 * C.hessianSize (A.Φ z) :=
  C.source_bound (A.Φ z) hn (A.spatialFrame_spatial i z hz) (A.spatialFrame_spatial l z hz)
    ((A.spatialFrame_ortho hz i i).trans (if_pos rfl))
    ((A.spatialFrame_ortho hz l l).trans (if_pos rfl))

theorem curl_entry (hn : 1/2 ≤ lapse I g t (A.Φ z)) (hv : C.metric.Vacuum)
    (hz : z ∈ D) (i j l : Fin 3) :
    |g (A.Φ z) (A.curl z i j) (A.spatialFrame l z)| ≤ A.curlSource C z := by
  have hr : A.metric.ricciJet 0 (A.Φ z) = 0 := hv _
  have hZ := A.spatialFrame_spatial l z hz
  have h₀ : 0 ≤ C.normSqK (A.Φ z) + 2 * C.hessianSize (A.Φ z) := by
    unfold Connection.Setting.normSqK Connection.Setting.hessianSize
    positivity
  have hs (i j : Fin 3) : A.curl z i j = -A.curl z j i := by rw [curl,curl,neg_sub]
  have hg (j : Fin 2) : |g (A.Φ z) (A.curl z 0 j.succ) (A.spatialFrame l z)| ≤
      A.curlSource C z := by
    have h := A.curvature_row hr hz j.succ 0 (slot l) 0
    rw [← A.slot_eq] at h
    rw [A.curl_generator C hz j hZ,curlSource,add_assoc]
    exact (abs_add_le _ _).trans (add_le_add h (A.source_entry C hn hz j.succ l))
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · rw [curl,sub_self,map_zero,zero_apply,abs_zero]
    exact A.curlSource_nonneg C z
  · exact hg j
  · rw [hs,map_neg,neg_apply,abs_neg]
    exact hg i
  · have h := A.curvature_row hr hz i.succ j.succ (slot l) 0
    rw [← A.slot_eq] at h
    rw [A.curl_screen C hz i j hZ,abs_neg,curlSource,add_assoc]
    exact h.trans (le_add_of_nonneg_right h₀)

theorem trace_entry (hn : 1/2 ≤ lapse I g t (A.Φ z)) (hv : C.metric.Vacuum)
    (hz : z ∈ D) (l : Fin 3) :
    |g (A.Φ z) (A.trace z) (A.spatialFrame l z)| ≤ A.curlSource C z := by
  have h := A.normal_row (hv _) hz (slot l) 0
  rw [← A.slot_eq] at h
  rw [A.trace_pair C (C.vacuum_momentum hv) hz (A.spatialFrame_spatial l z hz),curlSource,
    add_assoc]
  exact (abs_add_le _ _).trans (add_le_add h (A.source_entry C hn hz 0 l))

/-- The first estimate, with an explicit numerical constant. -/
theorem curl_bound (hn : 1/2 ≤ lapse I g t (A.Φ z)) (hv : C.metric.Vacuum)
    (hz : z ∈ D) : A.curlSize z + A.traceSize z ≤
    64 * (A.goodRows z + C.hessianSize (A.Φ z) + C.normSqK (A.Φ z)) := by
  have hc := A.curlSource_nonneg C z
  have h₁ : A.curlSize z ≤ 6 * A.curlSource C z := by
    rw [curlSize,Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, 3 * A.curlSource C z ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          A.square_bound hz (A.curl_spatial z i j) (A.curl_entry C hn hv hz i j)
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        nlinarith only [sq_nonneg (A.curlSource C z)]
  have h₂ : A.traceSize z ≤ 2 * A.curlSource C z := by
    rw [traceSize,Real.sqrt_le_left (by positivity)]
    refine (A.square_bound hz (A.trace_spatial z) (A.trace_entry C hn hv hz)).trans ?_
    nlinarith only [sq_nonneg (A.curlSource C z)]
  have hg := A.goodRows_nonneg z
  have hk : 0 ≤ C.normSqK (A.Φ z) := by unfold Connection.Setting.normSqK; positivity
  have hs : 0 ≤ C.hessianSize (A.Φ z) := Real.sqrt_nonneg _
  unfold curlSource at h₁ h₂
  linarith

private theorem derivative_entry (hz : z ∈ D) (i l : Fin 3) :
    |g (A.Φ z) (∇ A.T (A.Φ z) (A.push z (A.frame z i))) (A.spatialFrame l z)| ≤
      √(C.normSqA (A.Φ z)) + √(C.normSqK (A.Φ z)) := by
  have hu (i) : g (A.Φ z) (A.spatialFrame i z) (A.spatialFrame i z) = 1 :=
    (A.spatialFrame_ortho hz i i).trans (if_pos rfl)
  have hk (i) : |g (A.Φ z) (∇ A.T (A.Φ z) (A.spatialFrame i z)) (A.spatialFrame l z)| ≤
      √(C.normSqK (A.Φ z)) :=
    C.normal_bound (A.Φ z) (A.spatialFrame_spatial i z hz) (A.spatialFrame_spatial l z hz)
      (hu i) (hu l)
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [A.push_frame_zero hz,map_add,A.T_deriv C,map_add,add_apply]
    exact (abs_add_le _ _).trans (add_le_add
      (C.acceleration_bound (A.Φ z) (A.spatialFrame_spatial l z hz) (hu l)) (hk 0))
  · rw [A.push_frame_succ]
    exact (hk _).trans (le_add_of_nonneg_left (Real.sqrt_nonneg _))

theorem curvature_entry (hv : C.metric.Vacuum) (hz : z ∈ D) (i j l m : Fin 3) :
    |g (A.Φ z) (A.bundleCurvature z i j l) (A.spatialFrame m z)| ≤
      8 * A.goodRows z + 4 * (C.normSqK (A.Φ z) + C.normSqA (A.Φ z)) := by
  have h := A.curvature_row (hv _) hz i j (slot m) (slot l)
  rw [← A.slot_eq,← A.slot_eq] at h
  have hd := A.derivative_entry C hz
  have hk : 0 ≤ C.normSqK (A.Φ z) := by unfold Connection.Setting.normSqK; positivity
  have ha : 0 ≤ C.normSqA (A.Φ z) := by unfold Connection.Setting.normSqA; positivity
  let q := √(C.normSqA (A.Φ z)) + √(C.normSqK (A.Φ z))
  have hq : 0 ≤ q := by positivity
  have hp (i j) : |g (A.Φ z) (∇ A.T (A.Φ z) (A.push z (A.frame z i))) (A.spatialFrame l z) *
      g (A.Φ z) (∇ A.T (A.Φ z) (A.push z (A.frame z j))) (A.spatialFrame m z)| ≤ q * q := by
    rw [abs_mul]
    exact mul_le_mul (hd i l) (hd j m) (abs_nonneg _) hq
  have hs : q * q ≤ 2 * (C.normSqK (A.Φ z) + C.normSqA (A.Φ z)) := by
    have h₁ := Real.sq_sqrt hk
    have h₂ := Real.sq_sqrt ha
    nlinarith only [h₁,h₂,sq_nonneg (√(C.normSqA (A.Φ z)) - √(C.normSqK (A.Φ z)))]
  rw [bundleCurvature,A.curvatureE_pair hz i j l (A.spatialFrame_spatial m z hz)]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  linarith [hp i j,hp j i]

/-- The second estimate, with an explicit numerical constant. -/
theorem bundle_bound (hv : C.metric.Vacuum) (hz : z ∈ D) : A.curvatureSize z ≤
    72 * (A.goodRows z + C.normSqK (A.Φ z) + C.normSqA (A.Φ z)) := by
  have hg := A.goodRows_nonneg z
  have hk : 0 ≤ C.normSqK (A.Φ z) := by unfold Connection.Setting.normSqK; positivity
  have ha : 0 ≤ C.normSqA (A.Φ z) := by unfold Connection.Setting.normSqA; positivity
  let q := 8 * A.goodRows z + 4 * (C.normSqK (A.Φ z) + C.normSqA (A.Φ z))
  have hq : 0 ≤ q := by positivity
  have h : A.curvatureSize z ≤ 9 * q := by
    rw [curvatureSize,Real.sqrt_le_left (by positivity)]
    calc
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _l : Fin 3, 3 * q ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
          A.square_bound hz (A.bundleCurvature_spatial z i j l) (A.curvature_entry C hv hz i j l)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        ring
  refine h.trans ?_
  change 9 * (8 * A.goodRows z + 4 * (C.normSqK (A.Φ z) + C.normSqA (A.Φ z))) ≤ _
  linarith

/-- `st:first-optical:twisted`, on the whole closed cylinder. -/
theorem twisted (C : Connection.Setting I g t) (hn : ∀ p, 1/2 ≤ lapse I g t p)
    (hv : C.metric.Vacuum) : ∀ z ∈ D,
    A.curlSize z + A.traceSize z ≤
        64 * (A.goodRows z + C.hessianSize (A.Φ z) + C.normSqK (A.Φ z)) ∧
      A.curvatureSize z ≤ 72 * (A.goodRows z + C.normSqK (A.Φ z) + C.normSqA (A.Φ z)) :=
  fun _ hz => ⟨A.curl_bound C (hn _) hv hz,A.bundle_bound C hv hz⟩

end Curvature.Optical.Cylinder.Data

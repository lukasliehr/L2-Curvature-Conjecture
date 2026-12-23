import Curvature.Strategy.Provisional.Frame.Broad
import Curvature.Strategy.Provisional.Ordinary.LapseBounds
import Curvature.Strategy.Provisional.Ordinary.SharpBounds

/-!
# The parallel graph frame on every broad face

Lemma `st:fd152-2:frame`. Under the cap bounds, the ordinary bounds, the first broad row and the
pointwise bound of the gradient of the lapse, the positive orthonormal cap frame of a graph face
extends uniquely to a smooth positive orthonormal parallel frame on the whole prefix. The metric,
the connection and the frame form a planar setting with one constant `K_f`, chosen from
`D, C, C_o, C_ℓ` before the prefix, the sizes and the face.

`PlanarSetting.time_connection` is the statement `D_t = ∇^P_{nL}` announced in
`st:fd152-2:sharp-bounds`, for every planar setting in the graph labels.
-/

open Filter Function MeasureTheory Module Set Manifold IsManifold
open scoped Curvature.Optical.Slab ContDiff ENNReal Manifold Topology
noncomputable section
set_option synthInstance.maxSize 2048

namespace Curvature.Strategy.Provisional

open Angular (Space Sphere)
open Dispersive.Rays (TransportedDatum nablaL)
open Heat (Profiles)
open Initial.Annulus (CutoffInput Parameters)
open Optical
open Optical.Lapse (slab)
open Optical.Lapse.Framed (len)
open Optical.NormalData (Event Sign)
open Sharp.Frame (basis)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {S Λ D : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ} {o : T.slab.Oriented}

local notation "𝓧" => ClosedData.cylinder 0 S R₂

namespace PrefixLabels

variable (L : PrefixLabels h o) (H : L.Comparison D) (σ : Sign) (θ : Sphere) (c : ℝ) {k : ℕ}
  {z : ℝ × R₂}

/-- The connection of the graph face is `γ(D_tZ_v,Z_w) = nχ(Z_v,Z_w)`. -/
theorem setting_connection (hz : z ∈ 𝓧) (v w : R₂) :
    (L.setting H σ θ c).γ z ((L.setting H σ θ c).A z v) w =
      T.slab.n ((L.graphChart σ θ).face c z) *
        chiField T σ θ ((L.graphChart σ θ).face c z)
          ![(L.graphChart σ θ).push (z.1,(c,z.2)) v,(L.graphChart σ θ).push (z.1,(c,z.2)) w] := by
  refine ((L.setting H σ θ c).P.A_apply ((L.setting H σ θ c).on_face hz) v w).trans ?_
  refine ((L.setting H σ θ c).P.K_apply z v w).trans ?_
  refine congrArg (T.slab.n ((L.graphChart σ θ).face c z) * ·) ?_
  refine ((L.setting H σ θ c).P.χ_apply z v w).symm.trans ?_
  have h₁ : bilinear ((L.setting H σ θ c).χ z) v w =
      Optical.value ((L.graphChart σ θ).planeField c (chiField T σ θ) z) ![v,w] := by
    rw [L.chi_eq H σ θ c hz,value_two]
    rfl
  refine h₁.trans ((L.value_planeField H σ θ c _ hz _).trans ?_)
  refine congrArg (chiField T σ θ _) (funext fun i => ?_)
  fin_cases i
  · exact L.branch_vector H σ θ c hz v
  · exact L.branch_vector H σ θ c hz w

end PrefixLabels

namespace FaceChart.PlanarSetting

variable {L : PrefixLabels h o} (H : L.Comparison D) {σ : Sign} {θ : Sphere} {c K : ℝ} {k : ℕ}
  (Q : (L.graphChart σ θ).PlanarSetting c K) {z : ℝ × R₂}
include H

/-- The connection of a planar setting in the graph labels is the one of the graph face. -/
theorem connection_eq (hz : z ∈ 𝓧) : Q.A.B z = (L.setting H σ θ c).A z := by
  obtain ⟨t,y⟩ := z
  have ht : t ∈ Icc 0 S := hz.1
  refine ContinuousLinearMap.ext fun v => sub_eq_zero.mp ?_
  let u := Q.A.B (t,y) v - (L.setting H σ θ c).A (t,y) v
  have hg (v w : R₂) : (Q.A.P t).g y v w = (L.setting H σ θ c).γ (t,y) v w :=
    (Q.metric t ht y v w).trans (L.branch_metric H σ θ c hz v w).symm
  have h₁ : (Q.A.P t).g y u u = 0 := by
    have h₂ := (Q.connection t ht y v u).trans (L.setting_connection H σ θ c hz v u).symm
    change (Q.A.P t).g y (Q.A.B (t,y) v - (L.setting H σ θ c).A (t,y) v) u = 0
    rw [ContinuousLinearMap.map_sub₂,h₂,hg,sub_self]
  have h₃ := ((Q.A.P t).bounds y u).1
  rw [h₁] at h₃
  have h₄ := inv_pos.mpr (zero_lt_one.trans_le (Q.A.P t).one_le)
  have h₅ : ‖u‖^2 ≤ 0 := nonpos_of_mul_nonpos_right h₃ h₄
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h₅ (sq_nonneg _)))

/-- The time connection of a planar setting in the graph labels is `D_t = ∇^P_{nL}` on every smooth
screen field of the face. -/
theorem time_connection {F : SlotField k} (hF : (T.phase σ).ScreenTensor θ F) (hz : z ∈ 𝓧) :
    SectionCurl.Dt (Icc 0 S) Q.A.B ((L.graphChart σ θ).planeField c F) z =
      T.slab.n ((L.graphChart σ θ).face c z) •
        (L.graphChart σ θ).planeField c (nablaL (T.phase σ) θ F) z :=
  (Dt_congr (Q.connection_eq H hz) _).trans (L.time_setting H σ θ c hF hz)

end FaceChart.PlanarSetting

/-! ### The lemma -/

/-- The conclusions of `st:fd152-2:frame` for broad-face data on the graph face of level c, with the
constant K. The chart is the graph face and the prescribed frame is the positive orthonormal cap
frame `γ_g(0)^{-1/2}∂_y`. The time connection of the data is `D_t = ∇^P_{nL}`. In `bounds` the
parallel frame is the unique smooth parallel extension of the cap frame, it is orthonormal, and the
three deviations are at most `K(r+η)`, the mixed derivatives and the rotation at most `Kη`. The
frame is positive with `(T,N)` for the orientation of the prefix. The metric, the connection and
the frame are a planar setting with the constant K. -/
structure FaceChart.ParallelFrame {σ : Sign} {θ : Sphere} (C : FaceChart T σ θ)
    (o : T.slab.Oriented) (c : ℝ) {η r K₀ Λ' : ℝ} (B : BroadFace S η r K₀ Λ' Space Space)
    (K : ℝ) : Prop where
  point : ∀ z, B.Φ z = C.face c z
  cap : ∀ (y : R₂) (i j : Fin 2), B.e y i j = C.rootMatrix (0,(c,y)) j i
  time : ∀ {k : ℕ} {F : SlotField k}, (T.phase σ).ScreenTensor θ F → ∀ z ∈ 𝓧,
    B.Dt (C.planeField c F) z =
      T.slab.n (C.face c z) • C.planeField c (nablaL (T.phase σ) θ F) z
  bounds : B.Bounds K
  positive : ∀ t ∈ Icc 0 S, ∀ y : R₂, 0 < (Tensor.transition (B.frame t y) basis).det ∧
    T.slab.volume o (C.face c (t,y)) ![T.slab.T (C.face c (t,y)),
      (T.phase σ).N (C.face c (t,y)) θ,C.push (t,(c,y)) (B.frame t y 0),
        C.push (t,(c,y)) (B.frame t y 1)] = 1
  setting : ∃ Q : C.PlanarSetting c K, Q.A.e = B.frame ∧ Q.A.B = B.A

namespace PrefixLabels.FrameInputs

variable {L : PrefixLabels h o} {p : Profiles} {C C_o C_ℓ a η r : ℝ}
  (I : L.FrameInputs p D C C_o C_ℓ a η r) (σ : Sign) (θ : Sphere) (c : ℝ)
include I

/-- The parallel frame of the broad-face data has all properties, with the constant of its
bounds. -/
theorem parallelFrame {K : ℝ} (hB : (I.broad σ θ c).Bounds K) :
    (L.graphChart σ θ).ParallelFrame o c (I.broad σ θ c) K where
  point _ := rfl
  cap y i j := L.branch_frame I.comparison σ θ c y i j
  time hF z hz := L.time_setting I.comparison σ θ c hF hz
  bounds := hB
  positive t ht y := by
    have hz : (t,y) ∈ 𝓧 := ⟨ht,mem_univ _⟩
    refine ⟨Bootstrap.positive_frame (I.broad σ θ c)
      (Bootstrap.Root.determinant ((L.branch I.comparison σ θ).P₀ c)) t ht y,?_⟩
    have hR := MassiveShear.Prefix.realizes_closed (phaseGeometry T o σ) θ
    have hp : (((L.graphChart σ θ).face c (t,y))).1 ∈ Icc 0 S := ht
    have hv := hB.oriented (t,y) hz
    have hd := (I.broad σ θ c).mem hz
    have h₀ := L.branch_vector I.comparison σ θ c hz ((I.broad σ θ c).frame t y 0)
    have h₁ := L.branch_vector I.comparison σ θ c hz ((I.broad σ θ c).frame t y 1)
    exact (frameVolume_congr (hR.flat_eq hp hd) (hR.T_eq hp) (hR.V_eq hp) h₀ h₁).symm.trans hv
  setting := by
    obtain ⟨A,hA,hg,hb,he⟩ := hB.planar
    have hm (t : ℝ) (ht : t ∈ Icc 0 S) (y v w : R₂) :
        (A.P t).g y v w = (L.setting I.comparison σ θ c).γ (t,y) v w := by
      rw [hg]
      exact congrArg (fun g : R₂ →L[ℝ] R₂ →L[ℝ] ℝ => g v w) ((I.broad σ θ c).P_g ht y)
    refine ⟨⟨A,hA,fun t ht y v w => ?_,fun t ht y v w => ?_,fun y i j => ?_⟩,he,hb⟩
    · exact (hm t ht y v w).trans
        (L.branch_metric I.comparison σ θ c (z := (t,y)) ⟨ht,mem_univ _⟩ v w)
    · rw [hm t ht,hb]
      exact L.setting_connection I.comparison σ θ c (z := (t,y)) ⟨ht,mem_univ _⟩ v w
    · rw [he]
      exact (congrArg (fun e : Sharp.Frame.Basis₂ => e i j) ((I.broad σ θ c).frame_zero y)).trans
        (L.branch_frame I.comparison σ θ c y i j)

end PrefixLabels.FrameInputs

/-- **Lemma** `st:fd152-2:frame`. Given `D, C, C_o, C_ℓ` there is a constant `K_f ≥ 1` such that
for all prefixes with labels, profiles and sizes under the hypotheses `FrameInputs` every graph
face has a parallel frame with the properties `ParallelFrame` for the constant `K_f`. -/
theorem exists_parallelFrame {D C C_o C_ℓ : ℝ} (hD : 1 ≤ D) (ho : 1 ≤ C_o) (hℓ : 1 ≤ C_ℓ) :
    ∃ K_f : ℝ, 1 ≤ K_f ∧ ∀ {S Λ : ℝ} {T : TransportedDatum S} {h : UniformDatum T Λ}
      {o : T.slab.Oriented} {L : PrefixLabels h o} {p : Profiles} {a η r : ℝ}
      (I : L.FrameInputs p D C C_o C_ℓ a η r) (σ : Sign) (θ : Sphere) (c : ℝ),
        (L.graphChart σ θ).ParallelFrame o c (I.broad σ θ c) K_f := by
  obtain ⟨K_f,hK,hB⟩ := BroadFace.broad_frame (E := Space) (M := Space)
    (PrefixLabels.frameCost_bounds (C := C) hD ho hℓ).1 (Bootstrap.one_le_ratio D)
  exact ⟨K_f,hK,fun I σ θ c => I.parallelFrame σ θ c (hB _)⟩

variable {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c} {p : Parameters A}
    {d : ℝ} {P : Choices p} {D₁ : CutoffInput p} {hs : D₁.d.η.toReal ≤ P.threshold} {z : Sizes}

/-- The hypotheses of `st:fd152-2:frame` for prefix inputs with labels, with the input size
`ε_in ≤ η` in the cap bounds and with the size η of the inputs. The gradient of the lapse is taken
in the adapted frame. -/
theorem Inputs.frameInputs (I : Inputs P D₁ hs S d z) {hc : Compared I.toFramed Λ}
    {L : I.Labels hc} {q : Profiles} {C C_o C_ℓ r : ℝ} (H : L.Comparison D)
    (hC : CapBounds L.toLabelCharts q D₁.d.η.toReal C) (ho : I.Ordinary L C_o) (hℓ : 1 ≤ C_ℓ)
    (hn : ∀ y ∈ slab S, len (I.ds I.n) y ≤ C_ℓ*z.η) (hr : r ∈ Icc 0 1)
    (hQ : ∀ (σ : Sign) (θ : Sphere) (a : ℝ), rayRow I.transported σ θ a S ≤ ENNReal.ofReal r) :
    L.FrameInputs q D C C_o C_ℓ D₁.d.η.toReal z.η r where
  size := z.η_mem
  input := I.input
  ray := hr
  one := hℓ
  comparison := H
  cap := hC
  ordinary := ho
  lapse _ ht x :=
    (leaf_lengths I.toFramed I.lapse_smooth ht x).1.symm.trans_le (hn _ ⟨ht,mem_univ x⟩)
  rays := hQ

end Curvature.Strategy.Provisional

import Curvature.Optical.Alignment.Actual
import Curvature.Strategy.Provisional.Bootstrap.Transfer

/-!
# Planar settings with a larger constant

For Lemma `st:fd152-4:alignment`. The alignment estimates use one constant `K` for all conditions,
and the planar settings of a prefix have their own constant `K_f ≤ K`. The conditions (P1)-(P4) are
upper bounds, so a setting at `K_f` is one at `K` with the same metrics, frame and connection. The
planar norms, the splittings and the bounds in `𝓑⁰` are the same for both.
-/

open Filter MeasureTheory Module Set
open scoped ContDiff ENNReal
noncomputable section
set_option synthInstance.maxSize 3072
set_option maxSynthPendingDepth 3

namespace Curvature.Optical

open Heat (Profiles)
open Heat.Parameter (Time)
open Sharp.Frame (Leaf Slab SlabField)
open Sharp.Interface (dt)

local notation "R₂" => EuclideanSpace ℝ (Fin 2)

variable {K K' T : ℝ} {a b : ℕ}

namespace Planar

/-- A planar geometry with a larger constant. -/
def Geometry.enlarge (A : Geometry K T) (h : K ≤ K') : Geometry K' T where
  time := A.time
  P t := Bootstrap.enlarge (A.P t) h
  metric := A.metric
  B := A.B
  connection := A.connection
  compatible := A.compatible
  e := A.e
  smooth := A.smooth
  ortho := A.ortho
  parallel := A.parallel
  bound := A.bound.trans (ENNReal.ofReal_le_ofReal h)

theorem Geometry.enlarge_agrees (A : Geometry K T) (h : K ≤ K') : A.Agrees (A.enlarge h) :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Geometry.Coordinates.enlarge {A : Geometry K T} (H : A.Coordinates) (h : K ≤ K') :
    (A.enlarge h).Coordinates where
  density t ht := (H.density t ht).trans (ENNReal.ofReal_le_ofReal h)
  vectors := H.vectors.trans (ENNReal.ofReal_le_ofReal h)
  initial := H.initial.trans (ENNReal.ofReal_le_ofReal h)

/-- The block norms with any outer exponent only depend on the metrics and the frames. -/
theorem mixed_blocks_congr (S : Slab K T) (S' : Slab K' T)
    (hg : ∀ t ∈ Icc 0 T, (S.P t).g = (S'.P t).g) (he : ∀ t ∈ Icc 0 T, S.e t = S'.e t)
    (p : Profiles) (q : ℝ≥0∞) (F : SlabField a b) : Bands.Pq p q S F = Bands.Pq p q S' F := by
  by_cases h : Bands.Admissible S F
  · refine (Bands.Pq_eq p q S h).trans (Eq.trans ?_
      (Bands.Pq_eq p q S' (slab_admissible S S' he h)).symm)
    exact tsum_congr fun j => congrArg _ (funext fun t => slab_dx S S' hg he p F j t)
  · have h' : ¬Bands.Admissible S' F := fun hh =>
      h (slab_admissible S' S (fun t ht => (he t ht).symm) hh)
    exact (Bands.outside p q S h).1.trans (Bands.outside p q S' h').1.symm

end Planar

namespace Alignment

open Angular (Sphere)
open Dispersive.Rays (TransportedDatum)
open Optical.NormalData (Sign)
open Planar (slab_admissible slab_dx mixed_blocks_congr)
open Strategy.Provisional

theorem admissible_congr (S : Slab K T) (S' : Slab K' T) (he : ∀ t ∈ Icc 0 T, S.e t = S'.e t)
    (F : Sharp.Interface.Field T a b) (t : Time T) : Sharp.Interface.admissible S.leaves F t ↔
      Sharp.Interface.admissible S'.leaves F t := by
  have h : (fun x => Sharp.Interface.entries S.leaves F (t,x)) =
      fun x => Sharp.Interface.entries S'.leaves F (t,x) := funext fun x => by
    have h := congrFun (he t t.2) x
    change Sharp.Frame.components (S.e t x) a b (F (t,x)) =
      Sharp.Frame.components (S'.e t x) a b (F (t,x))
    rw [h]
  unfold Sharp.Interface.admissible
  rw [InitialCap.mem_area,InitialCap.mem_area,h]

/-- The block norms on a set of times only depend on the metrics and the frames. -/
theorem blocksOn_congr (S : Slab K T) (S' : Slab K' T)
    (hg : ∀ t ∈ Icc 0 T, (S.P t).g = (S'.P t).g) (he : ∀ t ∈ Icc 0 T, S.e t = S'.e t)
    (p : Profiles) (q : ℝ≥0∞) (J : Set ℝ) (F : SlabField a b) :
    blocksOn p q S J F = blocksOn p q S' J F := by
  classical
  have h := admissible_congr S S' he (Slab.field F)
  have hd (j : ℕ) : (fun t => Planar.Bands.dx p (S.leaves t) (Planar.Bands.sample S F t) j) =
      fun t => Planar.Bands.dx p (S'.leaves t) (Planar.Bands.sample S' F t) j :=
    funext fun t => slab_dx S S' hg he p F j t
  unfold blocksOn
  refine if_congr (by simp only [h]) (tsum_congr fun j => ?_) rfl
  exact congrArg (fun f => eLpNorm (α := NullMeasurableSpace (Time T) (dt T)) f q
    ((dt T).completion.restrict {t | t.val ∈ J})) (hd j)

/-- The block norm of a leaf only depends on the metric and the frame. -/
theorem leafBesov_congr (p : Profiles) (L : Leaf K) (L' : Leaf K') (hg : L.P.g = L'.P.g)
    (he : L.e = L'.e) (F : R₂ → Tensor R₂ a b) : leafBesov p L F = leafBesov p L' F := by
  have hl : L.list F = L'.list F := funext fun x => by
    change Sharp.Frame.components (L.e x) a b (F x) = Sharp.Frame.components (L'.e x) a b (F x)
    rw [he]
  by_cases h : MemLp (L.list F) 2 volume
  · have h' : MemLp (L'.list F) 2 volume := hl ▸ h
    have hm := (InitialCap.mem_area L.P _).mpr h
    have hm' := (InitialCap.mem_area L'.P _).mpr h'
    rw [leafBesov,dif_pos hm,leafBesov,dif_pos hm']
    refine tsum_congr fun j => Planar.leaf_blocks L L' hg he p _ j (read_list L hm h) ?_
    exact (read_list L' hm' h').trans (MemLp.toLp_congr _ _ (.of_forall fun x =>
      (congrFun hl x).symm))
  · have h' : ¬MemLp (L'.list F) 2 volume := fun h' => h (hl.symm ▸ h')
    rw [leafBesov,dif_neg (mt (InitialCap.mem_area L.P _).mp h),leafBesov,
      dif_neg (mt (InitialCap.mem_area L'.P _).mp h')]

variable {S : ℝ} {D : TransportedDatum S} {σ : Sign} {θ : Sphere} {C : FaceChart D σ θ} {c : ℝ}

/-- A planar setting on a face with a larger constant. -/
def FaceSetting.enlarge (Q : FaceSetting C c K) (h : K ≤ K') : FaceSetting C c K' :=
  ⟨Q.A.enlarge h,Q.coordinates.enlarge h,Q.metric,Q.connection⟩

namespace FaceSetting
variable (Q : FaceSetting C c K) (h : K ≤ K') {k : ℕ}

theorem enlarge_energy (F : SlabField 0 k) : (Q.enlarge h).A.energy F = Q.A.energy F :=
  ((Q.A.enlarge_agrees h).energy_eq F).symm

theorem enlarge_faceE (F : SlotField k) : faceE (Q.enlarge h) F = faceE Q F :=
  Q.enlarge_energy h _

theorem enlarge_faceQ (F : SlotField k) : faceQ (Q.enlarge h) F = faceQ Q F := rfl

theorem enlarge_faceHalf (F : SlotField k) : faceHalf (Q.enlarge h) F = faceHalf Q F :=
  Bootstrap.same_graph (Q.A.enlarge h).initialLeaf Q.A.initialLeaf rfl rfl _ _

theorem enlarge_row : ordinaryRow (Q.enlarge h) = ordinaryRow Q := by
  simp only [ordinaryRow,enlarge_faceE,enlarge_faceQ]

theorem Splitting.enlarge {Q : FaceSetting C c K} {p : Profiles} {F : SlotField k} {M M' : ℝ}
    {P G : SlabField 0 (k+1)} (H : Q.Splitting p F M P G) (h : K ≤ K') (hM : M ≤ M') :
    (Q.enlarge h).Splitting p F M' P G where
  borel := H.borel
  borel_error := H.borel_error
  equation := H.equation
  bound := by
    refine le_trans (le_of_eq ?_) (H.bound.trans (ENNReal.ofReal_le_ofReal hM))
    exact congrArg₂ (· + ·) (Q.enlarge_energy h P)
      ((Q.A.enlarge_agrees h).blocks_eq Q.coordinates.density _ p G).symm

/-- The bounds in `𝓑⁰` do not see the constant of the planar setting. -/
theorem BesovBound.of_enlarge {Q : FaceSetting C c K} {h : K ≤ K'} {p : Profiles}
    {F : SlabField 0 k} {M : ℝ} (H : (Q.enlarge h).BesovBound p F M) : Q.BesovBound p F M := by
  have hg : ∀ t ∈ Icc 0 S, ((Q.A.toSlab Q.coordinates.density).P t).g =
      (((Q.enlarge h).A.toSlab (Q.enlarge h).coordinates.density).P t).g := fun _ _ => rfl
  have he : ∀ t ∈ Icc 0 S, (Q.A.toSlab Q.coordinates.density).e t =
      ((Q.enlarge h).A.toSlab (Q.enlarge h).coordinates.density).e t := fun _ _ => rfl
  refine ⟨?_,fun J hJ hc => ?_,fun t ht => ?_⟩
  · exact (mixed_blocks_congr _ _ hg he p ⊤ F).trans_le H.full
  · exact (blocksOn_congr _ _ hg he p ⊤ J F).trans_le (H.intervals J hJ hc)
  · have h₁ : (Q.A.leaf t ht).P.g = ((Q.enlarge h).A.leaf t ht).P.g := rfl
    have h₂ : (Q.A.leaf t ht).e = ((Q.enlarge h).A.leaf t ht).e := rfl
    exact (leafBesov_congr p _ _ h₁ h₂ _).trans_le (H.times t ht)

end FaceSetting

/-- The conclusions of `st:a16-alignment:actual` for the enlarged settings hold for the given
ones. -/
theorem Background.Outputs.of_enlarge {Λ K₀ η M : ℝ} {B : Background Λ S}
    {L : LabelCharts B.uniform}
    {Q : ∀ (σ : Sign) (θ : Sphere) (c : ℝ), FaceSetting (L.graphChart σ θ) c K} {h : K ≤ K'}
    {p : Profiles} (H : Background.Outputs (fun σ θ c => (Q σ θ c).enlarge h) p K₀ M η) :
    Background.Outputs Q p K₀ M η where
  shear σ θ c v hv x₀ m hm := (H.shear σ θ c v hv x₀ m hm).of_enlarge
  gradients σ θ c v hv x₀ m hm i := (H.gradients σ θ c v hv x₀ m hm i).of_enlarge
  isometry := H.isometry
  dispersive := H.dispersive

end Alignment
end Curvature.Optical

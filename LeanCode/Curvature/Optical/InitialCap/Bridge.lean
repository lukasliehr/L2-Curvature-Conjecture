import Curvature.Optical.InitialCap.Affine
import Curvature.Optical.InitialCap.Slopes

/-!
# The slice of a prepared input and the selected physical graphs

For Lemmas `st:fd062-3:cap-defects` and `st:fd096-3:expansion`. The lapse, projection and second
form of the slice are those of the selected graph, and the normal has the opposite sign. The
physical fields are jointly smooth. The defects of the normal and of its first two angular
derivatives are the negatives of the errors in the selected graph lemma.
-/

open Filter MeasureTheory Metric Set Matrix Manifold
open scoped ENNReal Real ContDiff Topology Manifold RealInnerProductSpace Matrix.Norms.Frobenius
noncomputable section

namespace Curvature.Optical.InitialCap

open Initial
open Angular (Sphere planeAt)
open Parabolic.Graph (Field Ambient Plane)
open Annulus (CutoffInput Parameters)
open PreparedInitial.Seed (Choices)
open Coercivity (radial radial_unit)
open CapArea (frame)

set_option maxHeartbeats 550000
set_option synthInstance.maxSize 3072
set_option backward.isDefEq.respectTransparency false

local notation "𝒜" => (ModelWithCorners.prod 𝓘(ℝ,Ambient) (𝓡 2))

/-- Smoothness of the radial extension in both variables gives joint smoothness. -/
theorem joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Sphere → Ambient → E}
    (h : ∀ (w : Sphere) (x : Ambient),
      ContDiffAt ℝ ∞ (fun p : Ambient × Ambient => J (radial p.2) p.1) (x,w.val)) :
    ContMDiff 𝒜 𝓘(ℝ,E) ∞ (fun z : Ambient × Sphere => J z.2 z.1) := by
  intro z
  have hi : ContMDiffAt 𝒜 𝓘(ℝ,Ambient × Ambient) ∞
      (fun z : Ambient × Sphere => (z.1,z.2.val)) z :=
    contMDiffAt_fst.prodMk_space
      ((contMDiff_coe_sphere (n := 2)).contMDiffAt.comp z contMDiffAt_snd)
  have he := (h z.2 z.1).contMDiffAt.comp z hi
  simpa only [Function.comp_def,radial_unit] using he

section Angle
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {w : Sphere}

/-- A fixed linear map commutes with the two angular derivatives. -/
theorem angle_map (L : E →L[ℝ] F) {z : Sphere → E} (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w)
    (e f : planeAt w) :
    AngularChain.d (fun q => L (z q)) w e = L (AngularChain.d z w e) ∧
    AngularChain.H (fun q => L (z q)) w e f = L (AngularChain.H z w e f) :=
  ⟨(SmoothProfile.proj_angular L hz e).symm,
    (SmoothProfile.proj_second L (AngularChain.extension hz) e.val f.val _).symm⟩

theorem angle_add {z z' : Sphere → E} (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w)
    (hz' : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z' w) (e f : planeAt w) :
    AngularChain.d (fun q => z q + z' q) w e =
      AngularChain.d z w e + AngularChain.d z' w e ∧
    AngularChain.H (fun q => z q + z' q) w e f =
      AngularChain.H z w e f + AngularChain.H z' w e f := by
  have hp : ContMDiffAt (𝓡 2) 𝓘(ℝ,E × E) ∞ (fun q => (z q,z' q)) w := hz.prodMk_space hz'
  obtain ⟨h₁,h₁'⟩ := angle_map (ContinuousLinearMap.fst ℝ E E) hp e f
  obtain ⟨h₂,h₂'⟩ := angle_map (ContinuousLinearMap.snd ℝ E E) hp e f
  obtain ⟨h₃,h₃'⟩ := angle_map
    (ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E) hp e f
  exact ⟨h₃.trans (congrArg₂ (· + ·) h₁.symm h₂.symm),
    h₃'.trans (congrArg₂ (· + ·) h₁'.symm h₂'.symm)⟩

theorem angle_neg {z : Sphere → E} (hz : ContMDiffAt (𝓡 2) 𝓘(ℝ,E) ∞ z w) (e f : planeAt w) :
    AngularChain.d (fun q => -z q) w e = -AngularChain.d z w e ∧
    AngularChain.H (fun q => -z q) w e f = -AngularChain.H z w e f :=
  angle_map (-ContinuousLinearMap.id ℝ E) hz e f

end Angle

/-! ## The bridge -/

theorem Slice.regular (C : Slice) (h : ∀ x w, Dx C.u w x ≠ 0) : Bounds.Regular C.g C.u :=
  ⟨C.metric,C.seed,h⟩

section Bridge
variable (C : Slice) (r : Bounds.Regular C.g C.u) (w : Sphere) (x : Ambient)

theorem bridge_b : C.b w x = r.a w x := rfl

theorem bridge_N : C.N w x = -r.N w x := rfl

theorem bridge_proj : C.proj w x = r.project w x := by
  ext1 v
  change v - (C.phys w).dot x (C.N w x) v • C.N w x = v - r.cartesian.dot x (r.N w x) v • r.N w x
  rw [bridge_N C r,map_neg,_root_.neg_apply,neg_smul,smul_neg,neg_neg]
  rfl

theorem bridge_theta : C.theta w x = r.theta w x := by
  ext v z
  refine Eq.trans ?_ ((r.phase w).theta_hessian (mem_univ x) v z).symm
  change C.b w x * (C.phys w).hess (C.phase w) x (C.proj w x v) (C.proj w x z) = _
  rw [bridge_proj C r]
  rfl

include r in
/-- The physical lapse and normal are jointly smooth. -/
theorem bridge_smooth : ContMDiff 𝒜 𝓘(ℝ,ℝ) ∞ (fun z : Ambient × Sphere => C.b z.2 z.1) ∧
    ContMDiff 𝒜 𝓘(ℝ,Ambient) ∞ (fun z : Ambient × Sphere => C.N z.2 z.1) :=
  ⟨joint (J := C.b) fun w x => SelectedCartesian.radial_a r w x,
    joint (J := C.N) fun w x => (SelectedCartesian.radial_N r w x).neg⟩

/-- The error of the increasing normal. -/
def normalError (z : Sphere) (x : Ambient) : Ambient := r.N z x - z.val

theorem error_smooth : ContMDiff (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun z => normalError C r z x) :=
  ShellPointwise.smooth_error r x

theorem normal_split : (fun z => C.N z x) = fun z => -(normalError C r z x + z.val) :=
  funext fun z => by rw [bridge_N C r,normalError,sub_add_cancel]

theorem normal_defect : C.N w x + w.val = -normalError C r w x := by
  rw [bridge_N C r,normalError]
  abel

theorem first_defect (e : planeAt w) :
    C.W w x e + e.val = -AngularChain.d (fun z => normalError C r z x) w e := by
  have hi : ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun z : Sphere => z.val) w :=
    contMDiff_coe_sphere w
  have hs := error_smooth C r x w
  have ha : ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun z : Sphere => normalError C r z x + z.val) w :=
    hs.add hi
  change AngularChain.d (fun z => C.N z x) w e + e.val = _
  rw [normal_split C r x,(angle_neg ha e e).1,(angle_add hs hi e e).1,SmoothProfile.angular_id]
  abel

theorem second_defect (e f : planeAt w) :
    C.normalHessian w x e f - ⟪e,f⟫ • w.val =
      -AngularChain.H (fun z => normalError C r z x) w e f := by
  have hi : ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun z : Sphere => z.val) w :=
    contMDiff_coe_sphere w
  have hs := error_smooth C r x w
  have ha : ContMDiffAt (𝓡 2) 𝓘(ℝ,Ambient) ∞ (fun z : Sphere => normalError C r z x + z.val) w :=
    hs.add hi
  change AngularChain.H (fun z => C.N z x) w e f - _ = _
  rw [normal_split C r x,(angle_neg ha e f).2,(angle_add hs hi e f).2,inclusion_hessian]
  abel

end Bridge

/-- The levels of the selected physical graph are sections. -/
def bridge_section {g : Field} {u : Inversion.Seed} (R : Bounds.GraphData g u)
    (w : Sphere) (s : ℝ) : Section u w s where
  Q := (R.coords w).Q
  orthogonal := (R.coords w).orthogonal
  vertical := (R.coords w).vertical
  f := (R.coords w).slice s
  smooth := (R.coords w).slice_smooth s
  level := (R.coords w).range s
  regular x _ := R.regular x w

/-- The physical area of every section is the area of the selected graph. -/
theorem bridge_area {g : Field} {u : Inversion.Seed} (R : Bounds.GraphData g u) {w : Sphere}
    {s : ℝ} (S : Section u w s) : S.area g = (R.toRegular.area w s).map Subtype.val :=
  (S.area_unique (bridge_section R w s) g R.metric.smooth).trans (R.area_eq w s).symm

/-- Suprema over the levels of the selected graph bound the norm on every section. -/
theorem bridge_trace {g : Field} {u : Inversion.Seed} (R : Bounds.GraphData g u) {w : Sphere}
    {s : ℝ} (S : Section u w s) {E : Type*} [NormedAddCommGroup E] (F : Ambient → E)
    (q : ℝ≥0∞) : eLpNorm F q (S.area g) ≤ R.M w q F := by
  have hm : MeasurableSet ((R.phase w).level s) := by
    rw [R.level_eq]
    exact (EntireGraph.closed (R.coords w).orthogonal ((R.coords w).slice_smooth s)).measurableSet
  rw [bridge_area R S,(MeasurableEmbedding.subtype_coe hm).eLpNorm_map_measure]
  exact le_iSup (fun s => eLpNorm (fun x : ((R.phase w).level s) => F x.val) q
    (R.toRegular.area w s)) s

/-- The selected graphs apply to the seed of the choices, for every frame. -/
theorem bridge_seed {c : Extension.Classical.Choices} {A : Extension.Classical.Setup c}
    {p : Parameters A} (P : Choices p) : ∃ (L δ : ℝ), 1 ≤ L ∧ δ ∈ Ioc (0:ℝ) P.threshold ∧
      L * δ ≤ 1/4 ∧ ∀ (D : CutoffInput p) (hs : D.d.η.toReal ≤ P.threshold)
        (B : StripSelection.Frame), 0 < D.d.η.toReal → D.d.η.toReal ≤ δ →
          ∃ (r : Bounds.GraphData D.g (P.U D hs B)) (R : Bounds.GraphData D.h (P.U D hs B)),
            SelectedGraphs.Result D (P.graph D hs B) P.spatial L r R := by
  obtain ⟨W,h₁,h₂,h₃,h⟩ := SelectedGraphs.uniform P.strip P.spatial
  exact ⟨W.Cb,W.threshold,h₁,h₂,h₃,fun D hs B hp hd => h D hp hd (P.strip.uniform D hs) B⟩

end Curvature.Optical.InitialCap

import Lake
open Lake DSL

package «inverter-lyapunov-envelope» where
  leanOptions := #[
    ⟨`autoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.16.0"

@[default_target]
lean_lib «InverterLyapunov» where
  roots := #[`Spec, `SinBounds, `CertTree, `ProjectiveCertificate]

lean_lib CertTree2ndOrder

@[default_target]
lean_lib SecondOrderCertificate

@[default_target]
lean_lib TrajectoryStability

lean_lib CosBounds where
  roots := #[`CosBounds]

lean_lib CertTreeLossy where
  roots := #[`CertTreeLossy]

lean_lib LossyRingCertificate where
  roots := #[`LossyRingCertificate]

lean_lib SOSReflect where
  roots := #[`SOSReflect]

lean_lib FiveBusSOSData
lean_lib FiveBusLossySOS where
  roots := #[`FiveBusLossySOS]

lean_lib ThreeMachineSOSData
lean_lib ThreeMachineLossySOS where
  roots := #[`ThreeMachineLossySOS]

@[default_target]
lean_lib HybridCurrentLimitGFM

lean_lib SparseSOSReflect

@[default_target]
lean_lib NineBusSparseSOS

@[default_target]
lean_lib RobustParameterCert

@[default_target]
lean_lib CoupledPQVfCert

@[default_target]
lean_lib ProjectiveCBF where
  roots := #[`ProjectiveCBF]

@[default_target]
lean_lib NMinus1ContingencyCert

@[default_target]
lean_lib Case9RadialAutoCert

@[default_target]
lean_lib RobustBoxSineCert

@[default_target]
lean_lib ProjectiveCBFInverter

@[default_target]
lean_lib QuadraticCeiling

@[default_target]
lean_lib TrajectoryExistence

@[default_target]
lean_lib SolutionExistence

@[default_target]
lean_lib NMinus1ProjectiveFamily

@[default_target]
lean_lib Case9CoupledBoundary

@[default_target]
lean_lib ClearingTime

@[default_target]
lean_lib LimitedInverter

@[default_target]
lean_lib ClearingTimeCheck

@[default_target]
lean_lib ClearingTimePlants

@[default_target]
lean_lib ClearingTimeExistence

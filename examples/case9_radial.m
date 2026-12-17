function mpc = case9_radial
%CASE9_RADIAL  9-bus lossy radial grid-forming (GFM) microgrid feeder (d = 8).
%   Standard MATPOWER case format (v2) with 1 slack substation (Bus 1) and
%   8 radial GFM inverter buses (Buses 2..9) with R/X = 0.35.
mpc.version = '2';
mpc.baseMVA = 100;

%% bus data
%  bus_i type  Pd    Qd   Gs Bs area Vm   Va    baseKV zone Vmax Vmin
mpc.bus = [
    1    3    0.0   0.0  0  0  1    1.0  0.0   12.47  1    1.1  0.9;
    2    2    0.0   0.0  0  0  1    1.0  0.0   12.47  1    1.1  0.9;
    3    2    0.0   0.0  0  0  1    1.0  0.0   12.47  1    1.1  0.9;
    4    2    0.0   0.0  0  0  1    1.0  0.0   12.47  1    1.1  0.9;
    5    2    0.0   0.0  0  0  1    1.0  0.0   12.47  1    1.1  0.9;
    6    2    0.0   0.0  0  0  1    1.0  0.0   12.47  1    1.1  0.9;
    7    2    0.0   0.0  0  0  1    1.0  0.0   12.47  1    1.1  0.9;
    8    2    0.0   0.0  0  0  1    1.0  0.0   12.47  1    1.1  0.9;
    9    2    0.0   0.0  0  0  1    1.0  0.0   12.47  1    1.1  0.9;
];

%% generator data (GFM inverter power setpoints in MW)
%  bus Pg    Qg  Qmax Qmin Vg  mBase status Pmax Pmin
mpc.gen = [
    1   0.0  0.0  50  -50  1.0  100   1     100  -100;
    2  40.0  0.0  50  -50  1.0  100   1     100  -100;
    3  20.0  0.0  50  -50  1.0  100   1     100  -100;
    4  15.0  0.0  50  -50  1.0  100   1     100  -100;
    5  15.0  0.0  50  -50  1.0  100   1     100  -100;
    6  10.0  0.0  50  -50  1.0  100   1     100  -100;
    7  10.0  0.0  50  -50  1.0  100   1     100  -100;
    8  10.0  0.0  50  -50  1.0  100   1     100  -100;
    9  10.0  0.0  50  -50  1.0  100   1     100  -100;
];

%% branch data (radial star-feeder topology with R/X ~ 0.35)
%  fbus tbus  r       x       b     rateA rateB rateC ratio angle status angmin angmax
mpc.branch = [
    1    2    0.1095  0.3128  0.0   100   100   100   0     0     1      -68.75 68.75;
    2    3    0.1095  0.3128  0.0   100   100   100   0     0     1      -68.75 68.75;
    2    4    0.1095  0.3128  0.0   100   100   100   0     0     1      -68.75 68.75;
    2    5    0.1095  0.3128  0.0   100   100   100   0     0     1      -68.75 68.75;
    1    6    0.1095  0.3128  0.0   100   100   100   0     0     1      -68.75 68.75;
    1    7    0.1095  0.3128  0.0   100   100   100   0     0     1      -68.75 68.75;
    1    8    0.1095  0.3128  0.0   100   100   100   0     0     1      -68.75 68.75;
    1    9    0.1095  0.3128  0.0   100   100   100   0     0     1      -68.75 68.75;
];

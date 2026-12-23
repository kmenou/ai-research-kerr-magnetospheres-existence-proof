// Serial stand-in for OpenMP: the checkers only use omp_get_wtime and pragmas.
#pragma once
#include <chrono>
inline double omp_get_wtime(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}
inline int omp_get_thread_num(){return 0;}
inline int omp_get_max_threads(){return 1;}
